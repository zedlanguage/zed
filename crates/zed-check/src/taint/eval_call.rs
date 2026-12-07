//! Call, UFCS method, higher-order collection combinator, `@sanitizer`
//! accounting, and sink/parameter taint contract evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sink_demand::map_call_arg_param_indices;
use super::sinks::{SanitizerAuditEntry, TaintViolation, make_param_violation};
use super::transfer::{
    TaintVal, is_domain_read_method, is_domain_taint_method, is_elem_transform_method,
};

impl TaintBuilder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "call evaluator checks sinks, sanitizers, parameter taint bounds, and propagates summaries"
    )]
    pub(super) fn eval_call_taint(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let arg_vals = self.collect_arg_vals(call_eid, args, locals, expr_vals);
        let joined_args = arg_vals
            .iter()
            .copied()
            .fold(TaintVal::CLEAN, TaintVal::join);
        let mut targets = Vec::new();
        self.resolve_call_nodes(call_eid, Some(callee), &mut targets);
        if targets.is_empty() {
            self.collect_expr_fn_targets(callee, &mut targets);
        }

        if targets.is_empty()
            && let Some(val) = self.try_prelude_sanitizer(
                call_eid,
                callee,
                joined_args,
                in_cs,
                violations.is_some(),
            )
        {
            return val;
        }

        self.check_call_sinks(
            callee,
            &targets,
            args,
            &arg_vals,
            expr_vals,
            violations.as_deref_mut(),
        );

        if targets.is_empty() {
            return self.eval_unresolved_call_taint(
                call_eid,
                callee,
                args,
                &arg_vals,
                joined_args,
                summaries,
                param_paths,
                expr_vals,
                violations,
            );
        }

        let sp = Span::synthetic();
        self.apply_resolved_callees(
            call_eid,
            &targets,
            None,
            args,
            &arg_vals,
            0,
            sp,
            in_cs,
            summaries,
            param_paths,
            expr_vals,
            violations,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method evaluator handles HOF collection combinators, domain taint, sinks, and user methods"
    )]
    pub(super) fn eval_method_taint(
        &mut self,
        call_eid: ExprId,
        receiver: ExprId,
        method: SymId,
        args: &[CallArg],
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let recv_val = self.live_val(receiver, expr_vals);
        let arg_vals = self.collect_arg_vals(call_eid, args, locals, expr_vals);
        let mname = self.interner.resolve(method).unwrap_or("");
        let mut targets = Vec::new();
        if self.is_param_ufcs_call(call_eid, method) {
            self.record_param_ufcs_call(method, recv_val, args, &arg_vals);
        } else {
            self.resolve_method_nodes(call_eid, method, &mut targets);
        }

        if !self.is_user_run_method(mname, call_eid)
            && let Some(sink) = self.config.find_sink(mname, true).cloned()
        {
            let decl_nid = self.find_sink_decl_nid(&targets, mname);
            self.check_method_sink_call(
                &sink,
                decl_nid,
                receiver,
                recv_val,
                args,
                &arg_vals,
                expr_vals,
                violations.as_deref_mut(),
            );
        }

        if !targets.is_empty() {
            let mut full_args = Vec::with_capacity(arg_vals.len() + 1);
            full_args.push(recv_val);
            full_args.extend(arg_vals);
            let recv_sp = self.ast.expr_span(receiver).unwrap_or_else(Span::synthetic);
            return self.apply_resolved_callees(
                call_eid,
                &targets,
                Some(receiver),
                args,
                &full_args,
                1,
                recv_sp,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                violations,
            );
        }

        self.eval_unresolved_method_taint(
            call_eid, mname, receiver, recv_val, args, &arg_vals, in_cs, summaries, expr_vals,
            violations,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unresolved method taint handles domain reads, collection HOFs, and external UFCS HOFs"
    )]
    fn eval_unresolved_method_taint(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        receiver: ExprId,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        in_cs: bool,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if is_domain_read_method(mname) {
            let arg_join = arg_vals
                .iter()
                .copied()
                .fold(TaintVal::CLEAN, TaintVal::join);
            return TaintVal {
                val: recv_val.domain.join(arg_join.effective()),
                domain: recv_val.domain,
                secret: recv_val.secret.join(arg_join.secret),
                param_mask: recv_val.param_mask | arg_join.param_mask,
                outer_owner: recv_val.outer_owner.or(arg_join.outer_owner),
                outer_pmask: recv_val.outer_pmask | arg_join.outer_pmask,
            };
        }

        if is_domain_taint_method(mname) || is_elem_transform_method(mname) {
            return self.eval_collection_hof(
                call_eid, mname, recv_val, args, arg_vals, in_cs, summaries, violations,
            );
        }

        self.check_unresolved_hof_sink_args(
            call_eid,
            Some((receiver, recv_val)),
            args,
            arg_vals,
            summaries,
            expr_vals,
            violations,
        );
        arg_vals.iter().copied().fold(recv_val, TaintVal::join)
    }

    fn is_user_run_method(&self, mname: &str, call_eid: ExprId) -> bool {
        mname == "run"
            && self
                .selected_calls
                .and_then(|s| s.get(call_eid.0))
                .is_some_and(|d| {
                    !matches!(
                        self.resolved.defs.get(*d).map(|i| i.kind),
                        Some(DefKind::Prelude { .. })
                    )
                })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callee application checks param taint contracts, counts sanitizer invocations, and joins outputs"
    )]
    pub(super) fn apply_resolved_callees(
        &mut self,
        call_eid: ExprId,
        targets: &[u32],
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut out = TaintVal::CLEAN;
        let call_span = self.ast.expr_span(call_eid).unwrap_or(recv_span);
        let all_in_taint = arg_vals
            .iter()
            .fold(TaintSet::CLEAN, |acc, v| acc.join(v.effective()));
        let all_in_secret = arg_vals
            .iter()
            .fold(TaintSet::CLEAN, |acc, v| acc.join(v.secret));

        for &cn in targets {
            let nid = cn as usize;
            let sum = summaries[nid];
            self.apply_callee_sink_demands(
                nid,
                &sum,
                args,
                arg_vals,
                param_offset,
                recv_span,
                call_span,
                summaries,
                violations.as_deref_mut(),
            );
            self.apply_callee_param_fn_calls(
                call_eid,
                nid,
                receiver_expr,
                args,
                arg_vals,
                param_offset,
                recv_span,
                summaries,
                param_paths,
                expr_vals,
                violations.as_deref_mut(),
            );
            if sum.is_sanitizer {
                out = out.join(self.apply_sanitizer_callee(
                    nid,
                    &sum,
                    all_in_taint,
                    all_in_secret,
                    in_cs,
                    violations.is_some(),
                ));
                continue;
            }
            if let Some(vs) = violations.as_deref_mut() {
                self.check_callee_param_bounds(nid, args, arg_vals, param_offset, recv_span, vs);
            }
            let (mut call_val, mapped_taints) = self.apply_single_callee_mapped(
                nid,
                &sum,
                args,
                arg_vals,
                param_offset,
                all_in_secret,
                summaries,
            );
            self.apply_captured_and_lambda_flows(nid, &mut call_val, &mapped_taints);
            out = out.join(call_val);
        }
        out
    }

    fn try_prelude_sanitizer(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        joined_args: TaintVal,
        in_cs: bool,
        record_use: bool,
    ) -> Option<TaintVal> {
        let Some(Expr::Name(sym)) = self.ast.expr(callee) else {
            return None;
        };
        if !is_builtin_or_unresolved_callee(self.resolved, callee) {
            return None;
        }
        let name = self.interner.resolve(*sym)?;
        if !self.config.is_prelude_sanitizer(name) {
            return None;
        }
        if record_use {
            let span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
            self.record_prelude_sanitizer_use(name, span, joined_args.effective());
        }
        let sec = if in_cs && self.config.strict_cryptosafe_secrets {
            joined_args.secret
        } else {
            TaintSet::CLEAN
        };
        Some(TaintVal::from_set(TaintSet::CLEAN, sec))
    }

    fn apply_captured_and_lambda_flows(
        &mut self,
        nid: usize,
        call_val: &mut TaintVal,
        mapped_taints: &[TaintSet],
    ) {
        if let Some((cap_owner, cap_mask)) = self.node_captured_pmask.get(nid).copied().flatten() {
            if self.cur_eval_nid == Some(cap_owner) {
                call_val.param_mask |= cap_mask;
            } else {
                *call_val = call_val.join(TaintVal {
                    outer_owner: Some(cap_owner),
                    outer_pmask: cap_mask,
                    ..TaintVal::CLEAN
                });
            }
        }
        if self.record_flows
            && let TaintNodeKey::Lambda(lam_eid) = self.nodes[nid].key
        {
            for (slot, &t) in mapped_taints.iter().enumerate() {
                self.record_lambda_param_taint(lam_eid, slot, t);
            }
        }
    }

    pub(super) fn record_user_sanitizer_use(&mut self, nid: usize, in_taint: TaintSet) {
        if let TaintNodeKey::Def(d) = self.nodes[nid].key
            && let Some(&sidx) = self.sanitizer_by_def.get(&d)
        {
            self.sanitizers[sidx].call_count += 1;
            self.sanitizers[sidx].observed_input_taint =
                self.sanitizers[sidx].observed_input_taint.join(in_taint);
        }
    }

    fn collect_arg_vals(
        &mut self,
        call_eid: ExprId,
        args: &[CallArg],
        locals: &FastHashMap<DefId, TaintVal>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> Vec<TaintVal> {
        let mut out = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let tv = if let Some(v) = a.value {
                self.live_val(v, expr_vals)
            } else {
                let res = self
                    .resolved
                    .call_arg_pun_resolution(call_eid, idx)
                    .copied();
                self.lookup_resolution_taint(res.as_ref(), locals)
            };
            out.push(tv);
        }
        out
    }

    fn check_callee_param_bounds(
        &self,
        nid: usize,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        violations: &mut Vec<TaintViolation>,
    ) {
        let meta = &self.nodes[nid];
        for (idx, tv) in arg_vals.iter().enumerate().take(param_offset) {
            if let Some(param) = meta.params.get(idx)
                && let Some(max_t) = param.declared_taint
            {
                let actual = tv.effective();
                if !self.lattice.le(actual, max_t) {
                    violations.push(make_param_violation(
                        &meta.name,
                        idx,
                        actual,
                        max_t,
                        recv_span,
                        param.span,
                        &self.lattice,
                    ));
                }
            }
        }
        let param_indices = map_call_arg_param_indices(meta, args, param_offset);
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            let Some(param) = meta.params.get(pidx) else {
                continue;
            };
            let Some(max_t) = param.declared_taint else {
                continue;
            };
            let actual = arg_vals
                .get(pos + param_offset)
                .map_or(TaintSet::CLEAN, |v| v.effective());
            if !self.lattice.le(actual, max_t) {
                violations.push(make_param_violation(
                    &meta.name,
                    pidx,
                    actual,
                    max_t,
                    arg.span,
                    param.span,
                    &self.lattice,
                ));
            }
        }
    }

    pub(super) fn record_prelude_sanitizer_use(
        &mut self,
        name: &str,
        span: Span,
        in_taint: TaintSet,
    ) {
        if let Some(&idx) = self.sanitizer_by_prelude.get(name) {
            self.sanitizers[idx].call_count += 1;
            self.sanitizers[idx].observed_input_taint =
                self.sanitizers[idx].observed_input_taint.join(in_taint);
            return;
        }
        let idx = self.sanitizers.len();
        self.sanitizer_by_prelude.insert(name.to_owned(), idx);
        self.sanitizers.push(SanitizerAuditEntry {
            def_id: None,
            name: name.to_owned(),
            span,
            observed_input_taint: in_taint,
            output_taint: TaintSet::CLEAN,
            call_count: 1,
            is_prelude: true,
        });
    }
}
