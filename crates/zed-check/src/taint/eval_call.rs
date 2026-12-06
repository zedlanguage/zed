//! Call, UFCS method, higher-order collection combinator, `@sanitizer`
//! accounting, and sink/parameter taint contract evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sink_demand::resolve_arg_param_index;
use super::sinks::{SanitizerAuditEntry, TaintViolation, make_param_violation};
use super::transfer::{
    TaintVal, extract_secret_subset, is_domain_read_method, is_domain_taint_method,
    is_elem_transform_method,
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

        if targets.is_empty()
            && let Some(Expr::Name(sym)) = self.ast.expr(callee)
            && is_builtin_or_unresolved_callee(self.resolved, callee)
            && let Some(name) = self.interner.resolve(*sym)
            && self.config.is_prelude_sanitizer(name)
        {
            if violations.is_some() {
                let span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
                self.record_prelude_sanitizer_use(name, span, joined_args.effective());
            }
            let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                joined_args.secret
            } else {
                TaintSet::CLEAN
            };
            return TaintVal::from_set(TaintSet::CLEAN, sec);
        }

        if let Some(sink_name) = self.lookup_sink_for_callee(callee, false)
            && let Some(sink) = self.config.find_sink(&sink_name, false).cloned()
        {
            self.check_sink_call(&sink, args, &arg_vals, expr_vals, violations.as_deref_mut());
        }

        if targets.is_empty() {
            return self.live_val(callee, expr_vals).join(joined_args);
        }

        let sp = Span::synthetic();
        self.apply_resolved_callees(
            &targets, args, &arg_vals, 0, sp, in_cs, summaries, violations,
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
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let recv_val = self.live_val(receiver, expr_vals);
        let arg_vals = self.collect_arg_vals(call_eid, args, locals, expr_vals);
        let mname = self.interner.resolve(method).unwrap_or("");
        let mut targets = Vec::new();
        self.resolve_method_nodes(call_eid, method, &mut targets);

        let skip_user_run = mname == "run"
            && self
                .selected_calls
                .and_then(|s| s.get(call_eid.0))
                .is_some_and(|d| {
                    !matches!(
                        self.resolved.defs.get(*d).map(|i| i.kind),
                        Some(DefKind::Prelude { .. })
                    )
                });
        if !skip_user_run && let Some(sink) = self.config.find_sink(mname, true).cloned() {
            self.check_method_sink_call(
                &sink,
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
                &targets, args, &full_args, 1, recv_sp, in_cs, summaries, violations,
            );
        }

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
                mname, recv_val, args, &arg_vals, in_cs, summaries, violations,
            );
        }

        arg_vals.iter().copied().fold(recv_val, TaintVal::join)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callee application checks param taint contracts, counts sanitizer invocations, and joins outputs"
    )]
    pub(super) fn apply_resolved_callees(
        &mut self,
        targets: &[u32],
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut out = TaintVal::CLEAN;
        let all_in_taint = arg_vals
            .iter()
            .fold(TaintSet::CLEAN, |acc, v| acc.join(v.effective()));
        let all_in_secret = arg_vals
            .iter()
            .fold(TaintSet::CLEAN, |acc, v| acc.join(v.secret));

        for &cn in targets {
            let nid = cn as usize;
            let sum = summaries[nid];
            let vs_demand = violations.as_deref_mut();
            self.apply_callee_sink_demands(
                nid,
                &sum,
                args,
                arg_vals,
                param_offset,
                recv_span,
                vs_demand,
            );
            if sum.is_sanitizer {
                if violations.is_some() {
                    self.record_user_sanitizer_use(nid, all_in_taint);
                }
                let out_t = sum.declared_return_taint.unwrap_or(TaintSet::CLEAN);
                let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                    all_in_secret.join(sum.secret_taint)
                } else {
                    extract_secret_subset(out_t, &self.lattice)
                };
                out = out.join(TaintVal::from_set(out_t, sec));
                continue;
            }
            if let Some(vs) = violations.as_deref_mut() {
                self.check_callee_param_bounds(nid, args, arg_vals, param_offset, recv_span, vs);
            }
            let (mut call_val, mapped_taints) = apply_single_callee_mapped(
                &self.nodes[nid],
                &sum,
                args,
                arg_vals,
                param_offset,
                all_in_secret,
            );
            if let Some((cap_owner, cap_mask)) =
                self.node_captured_pmask.get(nid).copied().flatten()
            {
                if self.cur_eval_nid == Some(cap_owner) {
                    call_val.param_mask |= cap_mask;
                } else {
                    call_val = call_val.join(TaintVal {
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
            out = out.join(call_val);
        }
        out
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
        for (pos, arg) in args.iter().enumerate() {
            let pidx = resolve_arg_param_index(meta, arg, pos, param_offset);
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

    pub(super) fn stmt_block_taint(
        &self,
        sid: StmtId,
        no_tail: bool,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let get = |id: ExprId| self.live_val(id, expr_vals);
        match self.ast.stmt(sid) {
            Some(Stmt::Return(vs)) => vs.iter().fold(TaintVal::CLEAN, |acc, &v| acc.join(get(v))),
            Some(Stmt::While(c) | Stmt::Until(c)) => {
                let mut cv = get(*c);
                cv.domain = cv.domain.join(cv.val);
                cv
            }
            Some(Stmt::Initial { value, .. }) if no_tail => get(*value),
            Some(Stmt::Bind {
                local,
                targets,
                value,
                ..
            }) if (!*local && no_tail) || self.targets_have_prime(targets) => get(*value),
            Some(Stmt::Push { target, value })
                if target
                    .path
                    .iter()
                    .any(|&s| self.interner.resolve(s).is_some_and(|n| n.ends_with('\''))) =>
            {
                get(*value)
            }
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                match self.ast.decl(did) {
                    Some(Decl::Bind {
                        local,
                        targets,
                        value,
                        ..
                    }) if (!*local && no_tail) || self.targets_have_prime(targets) => get(*value),
                    _ => TaintVal::CLEAN,
                }
            }
            _ => TaintVal::CLEAN,
        }
    }

    fn targets_have_prime(&self, targets: &[BindTarget]) -> bool {
        targets.iter().any(|t| {
            matches!(
                t,
                BindTarget::Name(s)
                    if self.interner.resolve(*s).is_some_and(|n| n.ends_with('\''))
            )
        })
    }
}

fn apply_single_callee_mapped(
    meta: &CallableMeta,
    sum: &TaintSummary,
    args: &[CallArg],
    arg_vals: &[TaintVal],
    param_offset: usize,
    all_in_secret: TaintSet,
) -> (TaintVal, Vec<TaintSet>) {
    let slot_count = meta.params.len().max(arg_vals.len());
    let mut mapped_taints = vec![TaintSet::CLEAN; slot_count];
    let mut mapped_pmasks = vec![0u64; slot_count];
    for idx in 0..param_offset.min(arg_vals.len()) {
        mapped_taints[idx] = mapped_taints[idx].join(arg_vals[idx].effective());
        mapped_pmasks[idx] |= arg_vals[idx].param_mask;
    }
    for (pos, arg) in args.iter().enumerate() {
        let pidx = resolve_arg_param_index(meta, arg, pos, param_offset);
        if let Some(av) = arg_vals.get(pos + param_offset)
            && pidx < slot_count
        {
            mapped_taints[pidx] = mapped_taints[pidx].join(av.effective());
            mapped_pmasks[pidx] |= av.param_mask;
        }
    }
    let res_t = sum.apply_to_args(&mapped_taints);
    let mut res_pmask = 0u64;
    for (idx, &pm) in mapped_pmasks.iter().enumerate() {
        if sum.param_flows_to_return(idx) {
            res_pmask |= pm;
        }
    }
    let res_sec = sum.secret_taint.join(if sum.param_to_return_mask != 0 {
        all_in_secret
    } else {
        TaintSet::CLEAN
    });
    let mut res_outer_owner: Option<u32> = None;
    let mut res_outer_pmask = 0u64;
    let mut merge_outer = |pidx: usize, av: &TaintVal| {
        if sum.param_flows_to_return(pidx)
            && let Some(o) = av.outer_owner
        {
            if res_outer_owner == Some(o) {
                res_outer_pmask |= av.outer_pmask;
            } else if res_outer_owner.is_none() {
                res_outer_owner = Some(o);
                res_outer_pmask = av.outer_pmask;
            }
        }
    };
    for (idx, av) in arg_vals.iter().enumerate().take(param_offset) {
        merge_outer(idx, av);
    }
    for (pos, arg) in args.iter().enumerate() {
        let pidx = resolve_arg_param_index(meta, arg, pos, param_offset);
        if let Some(av) = arg_vals.get(pos + param_offset) {
            merge_outer(pidx, av);
        }
    }
    (
        TaintVal {
            val: res_t,
            domain: sum.domain_taint,
            secret: res_sec,
            param_mask: res_pmask,
            outer_owner: res_outer_owner,
            outer_pmask: res_outer_pmask,
        },
        mapped_taints,
    )
}
