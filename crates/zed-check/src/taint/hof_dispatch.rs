//! Interprocedural omitted-default taint evaluation, declared sink-default
//! checking, HOF callback contract/return-taint dispatch (`G-B6`), and
//! interprocedural collection HOF parameter-callback recording (`O-B4`/`G-B5`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::{
    ParamPathBind, collection_hof_synth_args, is_collection_cb_pos, make_param_sink_violation,
};
use super::sink_demand::{
    is_method_meta, map_call_arg_param_indices, map_labels_to_meta_indices, map_sink_or_meta_slots,
    sink_slot_demands_clean,
};
use super::sink_unresolved::resolve_pun_def;
use super::sinks::{TaintSinkRule, TaintViolation, make_param_violation};
use super::transfer::{TaintVal, extract_secret_subset};

impl TaintBuilder<'_> {
    /// Evaluates an omitted parameter default node `dnid` left-to-right against
    /// already-evaluated preceding parameter slots `prev_vals[0..pidx]` (`O-B6`/`G-B3`).
    pub(super) fn eval_omitted_param_default(
        &self,
        dnid: usize,
        summaries: &[TaintSummary],
        prev_vals: &[TaintVal],
    ) -> TaintVal {
        let sum = summaries[dnid];
        let prev_taints: Vec<TaintSet> = prev_vals.iter().map(|v| v.effective()).collect();
        let val = sum.apply_to_args(&prev_taints);
        let mut pmask = 0u64;
        let mut outer = OuterCaptures::EMPTY;
        let mut in_sec = TaintSet::CLEAN;
        for (idx, &pv) in prev_vals.iter().enumerate() {
            if sum.param_flows_to_return(idx) {
                pmask |= pv.param_mask;
                outer = outer.join(pv.outer);
                in_sec = in_sec.join(pv.secret);
            }
        }
        let mut tv = TaintVal {
            val,
            domain: sum.domain_taint,
            secret: sum.secret_taint.join(in_sec),
            param_mask: pmask,
            outer,
        };
        self.apply_captured_outer(dnid, &mut tv);
        tv
    }

    /// Checks omitted parameter defaults of a declared sink `decl_nid` against
    /// `rule`'s clean-arg slots (`O-B6` / `sqlQuery()` / `Db().query()`).
    #[expect(
        clippy::too_many_arguments,
        reason = "omitted sink default check maps supplied slots left-to-right and reports clean-slot violations"
    )]
    pub(super) fn check_omitted_sink_defaults(
        &mut self,
        rule: &TaintSinkRule,
        decl_nid: Option<usize>,
        supplied_vals: &[Option<TaintVal>],
        skip: usize,
        slot_offset: usize,
        call_span: Span,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(nid) = decl_nid else {
            return;
        };
        let params = self.nodes[nid].params.clone();
        if params.iter().skip(skip).all(|p| p.default_nid.is_none()) {
            return;
        }
        let mut prev_vals: Vec<TaintVal> = Vec::with_capacity(params.len());
        for (pidx, p) in params.iter().enumerate() {
            if let Some(Some(sv)) = supplied_vals.get(pidx) {
                prev_vals.push(*sv);
                continue;
            }
            if pidx < skip {
                prev_vals.push(TaintVal::CLEAN);
                continue;
            }
            let dtv = p.default_nid.map_or(TaintVal::CLEAN, |dnid| {
                self.eval_omitted_param_default(dnid as usize, summaries, &prev_vals)
            });
            prev_vals.push(dtv);
            if p.default_nid.is_none() {
                continue;
            }
            let slot = pidx - skip + slot_offset;
            let decl_meta = self.nodes.get(nid);
            if sink_slot_demands_clean(
                rule,
                decl_meta,
                self.interner,
                slot,
                Some(p.name),
                slot_offset,
            ) {
                self.record_and_report_sink(rule, slot, dtv, call_span, violations.as_deref_mut());
            }
        }
    }

    /// Evaluates the return taint of a concrete HOF callback `tid` invoked with
    /// `resolved_args` (honoring `@sanitizer` and captured outer parameters, `G-B6`).
    pub(super) fn eval_hof_callback_ret_val(
        &self,
        tid: usize,
        labels: &[Option<SymId>],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        in_cs: bool,
        summaries: &[TaintSummary],
    ) -> TaintVal {
        let sum = summaries[tid];
        let in_sec = resolved_args
            .iter()
            .fold(TaintSet::CLEAN, |acc, (_, tv, _, _)| acc.join(tv.secret));
        if sum.is_sanitizer {
            let out_t = sum.declared_return_taint.unwrap_or(TaintSet::CLEAN);
            let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                in_sec.join(sum.secret_taint)
            } else {
                extract_secret_subset(out_t, &self.lattice)
            };
            return TaintVal::from_set(out_t, sec);
        }
        let meta = &self.nodes[tid];
        let slot_indices = map_labels_to_meta_indices(meta, labels, 0);
        let max_idx = slot_indices.iter().copied().max().map_or(0, |m| m + 1);
        let count = meta.params.len().max(max_idx);
        let mut slot_vals = vec![TaintVal::CLEAN; count];
        let mut supplied = vec![false; count];
        for (k, &(_, tv, _, _)) in resolved_args.iter().enumerate() {
            let pidx = slot_indices[k];
            if pidx < count {
                supplied[pidx] = true;
                slot_vals[pidx] = slot_vals[pidx].join(tv);
            }
        }
        for (pidx, p) in meta.params.iter().enumerate() {
            if pidx < count
                && !supplied[pidx]
                && let Some(dnid) = p.default_nid
            {
                slot_vals[pidx] =
                    self.eval_omitted_param_default(dnid as usize, summaries, &slot_vals[..pidx]);
            }
        }
        let arg_taints: Vec<TaintSet> = slot_vals.iter().map(|v| v.effective()).collect();
        let val = sum.apply_to_args(&arg_taints);
        let mut pmask = 0u64;
        let mut outer = OuterCaptures::EMPTY;
        for (pidx, &sv) in slot_vals.iter().enumerate() {
            if sum.param_flows_to_return(pidx) {
                pmask |= sv.param_mask;
                outer = outer.join(sv.outer);
            }
        }
        let sec = sum.secret_taint.join(if sum.param_to_return_mask != 0 {
            in_sec
        } else {
            TaintSet::CLEAN
        });
        let mut out = TaintVal {
            val,
            domain: sum.domain_taint,
            secret: sec,
            param_mask: pmask,
            outer,
        };
        self.apply_captured_outer(tid, &mut out);
        out
    }

    /// Records synthetic `ParamFnCall` entries for collection HOF callbacks
    /// supplied via formal parameters or struct-parameter fields (`O-B4`/`G-B5`),
    /// returning the indices of parameter callbacks and their combined `param_mask`.
    #[expect(
        clippy::too_many_arguments,
        reason = "collection HOF recorder scans parameter callbacks and emits synthetic ParamFnCall edges"
    )]
    pub(super) fn record_collection_hof_param_cbs(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        concrete_cb_indices: &[usize],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (Vec<usize>, u64) {
        let last_idx = args.len().saturating_sub(1);
        let mut param_cb_indices = Vec::new();
        let mut param_cb_infos: Vec<(u64, Vec<SymId>)> = Vec::new();
        let mut cb_pmask = 0u64;
        for (idx, arg) in args.iter().enumerate() {
            if concrete_cb_indices.contains(&idx)
                || !is_collection_cb_pos(self.interner, mname, arg, idx, last_idx)
            {
                continue;
            }
            let av = arg_vals.get(idx).copied().unwrap_or(TaintVal::CLEAN);
            let access =
                self.resolve_arg_param_access(call_eid, idx, arg, av, param_paths, expr_vals);
            if let Some((pmask, path)) = access
                && pmask != 0
            {
                param_cb_indices.push(idx);
                cb_pmask |= pmask;
                param_cb_infos.push((pmask, path));
            }
        }
        if self.record_flows && !param_cb_infos.is_empty() {
            let extra_val = arg_vals
                .iter()
                .enumerate()
                .filter(|&(i, _)| {
                    !concrete_cb_indices.contains(&i) && !param_cb_indices.contains(&i)
                })
                .fold(TaintVal::CLEAN, |acc, (_, &v)| acc.join(v));
            let synth = collection_hof_synth_args(mname, recv_val, extra_val);
            for (pmask, path) in param_cb_infos {
                self.record_synthetic_param_fn_call(pmask, path, &synth);
            }
        }
        (param_cb_indices, cb_pmask)
    }

    fn resolve_arg_param_access(
        &self,
        call_eid: ExprId,
        idx: usize,
        arg: &CallArg,
        av: TaintVal,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> Option<(u64, Vec<SymId>)> {
        if let Some(e) = arg.value {
            if let Some(acc) = self.extract_param_field_access(e, param_paths, expr_vals) {
                return Some(acc);
            }
            if let Some(cur_nid) = self.cur_eval_nid {
                let flow = self.eval_expr_flow_in(e, Some(cur_nid));
                if let Some(r) = flow.param_refs.iter().find(|r| r.owner_nid == cur_nid) {
                    return Some((param_bit(r.param_idx), r.src_path.clone()));
                }
            }
            None
        } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, idx, arg) {
            if let Some(b) = param_paths.get(&d) {
                Some((b.pmask, b.prefix.clone()))
            } else if av.param_mask != 0 {
                Some((av.param_mask, Vec::new()))
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Checks declared parameter taint bounds on receiver, explicit args, and
    /// omitted sibling defaults (`O-B6`/`G-B3`).
    #[expect(
        clippy::too_many_arguments,
        reason = "parameter bound checker verifies receiver, explicit args, and omitted sibling defaults"
    )]
    pub(super) fn check_callee_param_bounds(
        &self,
        nid: usize,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        call_span: Span,
        summaries: &[TaintSummary],
        violations: &mut Vec<TaintViolation>,
    ) {
        let meta = &self.nodes[nid];
        let pcount = meta.params.len();
        let mut supplied = vec![false; pcount];
        let mut slot_vals = vec![TaintVal::CLEAN; pcount];
        for (idx, &tv) in arg_vals.iter().enumerate().take(param_offset) {
            if idx < pcount {
                supplied[idx] = true;
                slot_vals[idx] = tv;
            }
            self.check_single_param_bound(nid, idx, tv.effective(), recv_span, violations);
        }
        let param_indices = map_call_arg_param_indices(meta, args, param_offset);
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            let tv = arg_vals
                .get(pos + param_offset)
                .copied()
                .unwrap_or(TaintVal::CLEAN);
            if pidx < pcount {
                supplied[pidx] = true;
                slot_vals[pidx] = slot_vals[pidx].join(tv);
            }
            self.check_single_param_bound(nid, pidx, tv.effective(), arg.span, violations);
        }
        for (pidx, param) in meta.params.iter().enumerate() {
            if !supplied[pidx]
                && let Some(dnid) = param.default_nid
            {
                let dtv =
                    self.eval_omitted_param_default(dnid as usize, summaries, &slot_vals[..pidx]);
                slot_vals[pidx] = dtv;
                self.check_single_param_bound(nid, pidx, dtv.effective(), call_span, violations);
            }
        }
    }

    pub(super) fn check_single_param_bound(
        &self,
        nid: usize,
        pidx: usize,
        actual: TaintSet,
        arg_span: Span,
        violations: &mut Vec<TaintViolation>,
    ) {
        let meta = &self.nodes[nid];
        if let Some(param) = meta.params.get(pidx)
            && let Some(max_t) = param.declared_taint
            && !self.lattice.le(actual, max_t)
        {
            violations.push(make_param_violation(
                &meta.name,
                pidx,
                actual,
                max_t,
                arg_span,
                param.span,
                &self.lattice,
            ));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "HOF sink check validates explicit and omitted-default slots against sink rules"
    )]
    pub(super) fn check_hof_sink_call(
        &mut self,
        sink_name: &str,
        labels: &[Option<SymId>],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        call_span: Span,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(rule) = self.config.find_sink(sink_name, false).cloned() else {
            return;
        };
        let decl_nid = self.find_sink_decl_nid_by_name(sink_name);
        let param_len = decl_nid
            .and_then(|i| self.nodes.get(i))
            .map_or(0, |m| m.params.len());
        let mut supplied_vals: Vec<Option<TaintVal>> = vec![None; param_len];
        let slot_indices = map_sink_or_meta_slots(
            decl_nid.and_then(|i| self.nodes.get(i)),
            &rule,
            self.interner,
            labels,
            0,
        );
        for (k, &(lbl_opt, data_tv, data_expr, data_span)) in resolved_args.iter().enumerate() {
            let slot = slot_indices[k];
            if slot < supplied_vals.len() {
                supplied_vals[slot] = Some(data_tv);
            }
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            if sink_slot_demands_clean(&rule, decl_meta, self.interner, slot, lbl_opt, 0) {
                let (tv, sp) = self.sink_slot_val(&rule, data_expr, data_tv, data_span, expr_vals);
                self.record_and_report_sink(&rule, slot, tv, sp, violations.as_deref_mut());
            }
        }
        self.check_omitted_sink_defaults(
            &rule,
            decl_nid,
            &supplied_vals,
            0,
            0,
            call_span,
            summaries,
            violations,
        );
    }

    pub(super) fn check_hof_target_contract(
        &mut self,
        tid: usize,
        labels: &[Option<SymId>],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let slot_indices = map_labels_to_meta_indices(&self.nodes[tid], labels, 0);
        let sum = summaries[tid];
        let lam_eid = match self.nodes[tid].key {
            TaintNodeKey::Lambda(e) => Some(e),
            _ => None,
        };
        for (k, &(_, data_tv, _, data_span)) in resolved_args.iter().enumerate() {
            let pidx = slot_indices[k];
            if let Some(le) = lam_eid {
                self.record_lambda_param_taint(le, pidx, data_tv.effective());
            }
            self.check_target_param_slot(
                tid,
                &sum,
                lam_eid.is_some(),
                pidx,
                data_tv,
                data_span,
                violations.as_deref_mut(),
            );
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "HOF parameter slot check enforces sink demands and declared taint bounds"
    )]
    pub(super) fn check_target_param_slot(
        &mut self,
        tid: usize,
        sum: &TaintSummary,
        is_lambda: bool,
        pidx: usize,
        data_tv: TaintVal,
        data_span: Span,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        if (sum.param_sink_mask & param_bit(pidx)) != 0 {
            self.record_sink_demand(data_tv);
            let actual = data_tv.effective();
            if !is_lambda
                && let Some(vs) = violations.as_deref_mut()
                && !self.lattice.le(actual, TaintSet::CLEAN)
            {
                let meta = &self.nodes[tid];
                let pspan = meta.params.get(pidx).map_or(meta.span, |p| p.span);
                vs.push(make_param_sink_violation(
                    &meta.name,
                    pidx,
                    actual,
                    data_span,
                    pspan,
                    &self.lattice,
                ));
            }
        }
        if let Some(vs) = violations {
            self.check_single_param_bound(tid, pidx, data_tv.effective(), data_span, vs);
        }
    }

    pub(super) fn find_method_sink_decl_nid(
        &self,
        call_eid: ExprId,
        targets: &[u32],
        sink_name: &str,
    ) -> Option<usize> {
        if let Some(sel) = self.selected_calls {
            if let Some(&def_id) = sel.get(call_eid.0)
                && let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(def_id))
            {
                let meta = &self.nodes[nid as usize];
                if !meta.is_value_bind && meta.name == sink_name {
                    return Some(nid as usize);
                }
            }
            return self
                .find_sink_decl_nid_by_name(sink_name)
                .filter(|&i| !is_method_meta(&self.nodes[i]));
        }
        self.find_sink_decl_nid(targets, sink_name)
    }
}
