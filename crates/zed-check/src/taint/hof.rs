//! Higher-order collection combinators, infix callable evaluation, named-argument
//! parameter mapping, local closure/sink alias tracking, and punned identifier
//! taint lookup (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::{ClosureEnvMap, HofCallback};
use super::hof_carry::{
    carried_for_sanitizer_hof, combine_hof_value, hof_callback_arg_taints, hof_callback_pmask,
};
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::resolve_pun_def;
use super::sinks::TaintViolation;
use super::transfer::{TaintVal, extract_secret_subset, is_domain_taint_method};

impl TaintBuilder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF evaluator maps fold/map/where arguments, checks named fn/sink callbacks, and propagates secrets"
    )]
    pub(super) fn eval_collection_hof(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let (cb_indices, cb_targets) = self.collect_hof_callbacks(call_eid, args);
        let (param_cb_indices, param_cb_pmask) = self.record_collection_hof_param_cbs(
            call_eid,
            mname,
            recv_val,
            args,
            arg_vals,
            &cb_indices,
            param_paths,
            expr_vals,
        );
        let extra_val = arg_vals
            .iter()
            .enumerate()
            .filter(|&(i, _)| !cb_indices.contains(&i) && !param_cb_indices.contains(&i))
            .fold(TaintVal::CLEAN, |acc, (_, &v)| acc.join(v));
        let cb_arg_taints = hof_callback_arg_taints(mname, recv_val.val, extra_val.effective());
        let carried_secret = recv_val.secret.join(extra_val.secret);

        if cb_targets.is_empty() {
            return arg_vals.iter().copied().fold(recv_val, TaintVal::join);
        }
        let mut joined: Option<TaintVal> = None;
        for (arg_pos, target) in cb_targets {
            let res = self.eval_single_hof_target(
                mname,
                arg_pos,
                target,
                args,
                arg_vals,
                recv_val,
                extra_val,
                &cb_arg_taints,
                carried_secret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            );
            joined = Some(joined.map_or(res, |acc| acc.join(res)));
        }
        let mut out = joined.unwrap_or(recv_val);
        out.param_mask |= param_cb_pmask;
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "single HOF callback dispatcher routes sink callbacks and callable nodes"
    )]
    fn eval_single_hof_target(
        &mut self,
        mname: &str,
        arg_pos: usize,
        target: HofCallback,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let arg_label = args.get(arg_pos).and_then(|a| a.label);
        let arg_expr = args.get(arg_pos).and_then(|a| a.value);
        let arg_val = arg_vals.get(arg_pos).copied().unwrap_or(TaintVal::CLEAN);
        match target {
            HofCallback::Sink { name, span } => self.eval_hof_sink_cb(
                &name,
                span,
                recv_val,
                extra_val,
                cb_arg_taints,
                carried_secret,
                violations,
            ),
            HofCallback::Node {
                nid,
                lam_eid,
                arg_span,
            } => self.eval_hof_node_cb(
                mname,
                arg_pos,
                arg_label,
                arg_expr,
                arg_val,
                nid,
                lam_eid,
                arg_span,
                recv_val,
                extra_val,
                cb_arg_taints,
                carried_secret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations,
            ),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "node callback evaluator records lambda param taint, enforces sanitizer/param contracts, outer calls, and summaries"
    )]
    fn eval_hof_node_cb(
        &mut self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        arg_expr: Option<ExprId>,
        arg_val: TaintVal,
        nid: usize,
        lam_eid: Option<ExprId>,
        arg_span: Span,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if let Some(eid) = lam_eid
            && self.record_flows
        {
            cb_arg_taints
                .iter()
                .enumerate()
                .for_each(|(s, &t)| self.record_lambda_param_taint(eid, s, t));
        }
        let cb = summaries[nid];
        let flows = [recv_val, extra_val];
        let vs_demand = violations.as_deref_mut();
        self.apply_hof_callback_sink_demands(nid, &cb, flows, cb_arg_taints, arg_span, vs_demand);
        let outer_ret = self.eval_hof_outer_calls_if_any(
            nid,
            mname,
            arg_expr,
            arg_span,
            recv_val,
            extra_val,
            in_cs,
            summaries,
            param_paths,
            expr_vals,
            closure_envs,
            violations.as_deref_mut(),
        );
        if cb.is_sanitizer {
            return self.eval_hof_sanitizer_cb(
                mname,
                arg_pos,
                arg_label,
                nid,
                cb,
                recv_val,
                extra_val,
                cb_arg_taints,
                carried_secret.join(outer_ret.secret),
                in_cs,
                violations.is_some(),
            );
        }
        self.finish_hof_non_sanitizer_cb(
            mname,
            arg_pos,
            arg_label,
            arg_expr,
            arg_val,
            nid,
            &cb,
            arg_span,
            recv_val,
            extra_val,
            cb_arg_taints,
            carried_secret,
            closure_envs,
            violations,
            outer_ret,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "non-sanitizer HOF callback finisher checks param bounds and combines value, domain, and closure captures"
    )]
    fn finish_hof_non_sanitizer_cb(
        &mut self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        arg_expr: Option<ExprId>,
        arg_val: TaintVal,
        nid: usize,
        cb: &TaintSummary,
        arg_span: Span,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
        outer_ret: TaintVal,
    ) -> TaintVal {
        if let Some(vs) = violations {
            cb_arg_taints
                .iter()
                .enumerate()
                .for_each(|(p, &a)| self.check_single_param_bound(nid, p, a, arg_span, vs));
        }
        let cb_out_taint = cb.apply_to_args(cb_arg_taints);
        let cb_pmask = hof_callback_pmask(mname, cb, recv_val, extra_val);
        let outer = recv_val.outer.join(extra_val.outer);
        let mut out = if is_domain_taint_method(mname) {
            self.finish_domain_hof_val(
                mname,
                arg_pos,
                arg_label,
                recv_val,
                cb,
                cb_out_taint,
                carried_secret,
                cb_pmask,
                outer,
            )
        } else {
            combine_hof_value(
                mname,
                recv_val,
                extra_val,
                cb,
                cb_out_taint,
                carried_secret,
                cb_pmask,
                outer,
            )
        };
        self.apply_captured_outer(nid, &mut out);
        self.apply_closure_env_captures(nid, arg_expr, arg_val, closure_envs, &mut out);
        out.join(outer_ret)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "sanitizer callback accounts invocation, lowers value taint, and preserves cryptosafe secret"
    )]
    fn eval_hof_sanitizer_cb(
        &mut self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        nid: usize,
        cb: TaintSummary,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        count_use: bool,
    ) -> TaintVal {
        let carry = carried_for_sanitizer_hof(
            mname,
            arg_pos,
            arg_label,
            self.interner,
            recv_val,
            extra_val,
        );
        if count_use {
            let joined = cb_arg_taints
                .iter()
                .copied()
                .fold(TaintSet::CLEAN, TaintSet::join);
            self.record_user_sanitizer_use(nid, joined);
        }
        let out_t = cb.declared_return_taint.unwrap_or(TaintSet::CLEAN);
        let sec = if in_cs && self.config.strict_cryptosafe_secrets {
            carried_secret.join(cb.secret_taint)
        } else {
            extract_secret_subset(out_t, &self.lattice)
        };
        TaintVal {
            val: out_t.join(carry.val),
            domain: recv_val.domain.join(carry.domain),
            secret: sec.join(carry.secret),
            param_mask: carry.param_mask,
            outer: carry.outer,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "infix call evaluator checks sinks, sanitizers, param contracts, and resolved summaries"
    )]
    pub(super) fn eval_infix_taint(
        &mut self,
        eid: ExprId,
        op: SymId,
        lhs: ExprId,
        rhs: ExprId,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let lhs_val = self.live_val(lhs, expr_vals);
        let rhs_val = self.live_val(rhs, expr_vals);
        let arg_vals = [lhs_val, rhs_val];
        let lhs_sp = self.ast.expr_span(lhs).unwrap_or_else(Span::synthetic);
        let rhs_sp = self.ast.expr_span(rhs).unwrap_or_else(Span::synthetic);
        let call_sp = self.ast.expr_span(eid).unwrap_or(lhs_sp);
        let synth_args = [
            CallArg {
                label: None,
                value: Some(lhs),
                span: lhs_sp,
            },
            CallArg {
                label: None,
                value: Some(rhs),
                span: rhs_sp,
            },
        ];
        if let Some(san) = self.check_infix_sink_or_sanitizer(
            eid,
            op,
            &synth_args,
            &arg_vals,
            call_sp,
            in_cs,
            summaries,
            expr_vals,
            violations.as_deref_mut(),
        ) {
            return san;
        }
        let mut targets = Vec::new();
        self.resolve_call_nodes(eid, None, &mut targets);
        if targets.is_empty()
            && let Some(cands) = self.fn_defs.get(&op)
        {
            targets.extend(cands.iter().copied());
        }
        if targets.is_empty() {
            return lhs_val.join(rhs_val);
        }
        self.apply_resolved_callees(
            eid,
            None,
            TaintVal::CLEAN,
            &targets,
            None,
            &synth_args,
            &arg_vals,
            0,
            Span::synthetic(),
            in_cs,
            summaries,
            param_paths,
            expr_vals,
            closure_envs,
            violations,
        )
    }

    fn collect_hof_callbacks(
        &self,
        call_eid: ExprId,
        args: &[CallArg],
    ) -> (Vec<usize>, Vec<(usize, HofCallback)>) {
        let mut cb_indices = Vec::new();
        let mut all_targets = Vec::new();
        for (idx, arg) in args.iter().enumerate() {
            let mut sinks = Vec::new();
            let mut fn_nodes = Vec::new();
            if let Some(v) = arg.value {
                self.collect_expr_sinks(v, false, &mut sinks);
                self.collect_expr_fn_targets(v, &mut fn_nodes);
            } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, idx, arg) {
                self.collect_def_sinks(d, &mut sinks);
                self.collect_def_fn_targets(d, &mut fn_nodes);
            } else {
                continue;
            }
            let before = all_targets.len();
            for name in &sinks {
                all_targets.push((
                    idx,
                    HofCallback::Sink {
                        name: name.clone(),
                        span: arg.span,
                    },
                ));
            }
            for nid in fn_nodes {
                let meta = &self.nodes[nid as usize];
                if sinks.iter().any(|s| s == &meta.name) {
                    continue;
                }
                let lam_eid = if let TaintNodeKey::Lambda(e) = meta.key {
                    Some(e)
                } else {
                    None
                };
                let cb = HofCallback::Node {
                    nid: nid as usize,
                    lam_eid,
                    arg_span: arg.span,
                };
                all_targets.push((idx, cb));
            }
            if all_targets.len() > before {
                cb_indices.push(idx);
            }
        }
        (cb_indices, all_targets)
    }
}
