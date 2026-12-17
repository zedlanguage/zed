//! Call, UFCS method, higher-order collection combinator, `@sanitizer`
//! accounting, and sink/parameter taint contract evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::closure_env::ClosureEnvMap;
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
use super::param_flow::ParamPathBind;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

struct CalleeApplyCtx<'a> {
    call_eid: ExprId,
    callee_expr: Option<ExprId>,
    callee_val: &'a TaintVal,
    receiver_expr: Option<ExprId>,
    args: &'a [CallArg],
    arg_vals: &'a [TaintVal],
    param_offset: usize,
    positional: bool,
    recv_span: Span,
    call_span: Span,
    all_in_taint: TaintSet,
    all_in_secret: TaintSet,
    in_cs: bool,
    summaries: &'a [TaintSummary],
    param_paths: &'a FastHashMap<DefId, ParamPathBind>,
    call_chains: &'a CallChainMap,
    expr_vals: &'a DenseMap<u32, TaintVal>,
}

impl TaintBuilder<'_> {
    fn resolve_or_collect_call_targets(&self, call_eid: ExprId, callee: ExprId) -> Vec<u32> {
        let mut targets = Vec::new();
        self.resolve_call_nodes(call_eid, Some(callee), &mut targets);
        if targets.is_empty() {
            self.collect_expr_fn_targets(callee, &mut targets);
        }
        targets
    }

    fn resolve_method_targets(
        &mut self,
        call_eid: ExprId,
        method: SymId,
        recv_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) -> Vec<u32> {
        let mut targets = Vec::new();
        if self.is_param_ufcs_call(call_eid, method) {
            self.record_param_ufcs_call(method, recv_val, args, arg_vals);
        } else {
            self.resolve_method_nodes(call_eid, method, &mut targets);
        }
        targets
    }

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
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let prev_call = self.cur_call_eid.replace(call_eid);
        let callee_val = self.live_val(callee, expr_vals);
        let arg_vals = self.collect_arg_vals(call_eid, args, locals, expr_vals);
        let joined_args = arg_vals
            .iter()
            .fold(TaintVal::CLEAN, |acc, av| acc.join(av));
        let targets = self.resolve_or_collect_call_targets(call_eid, callee);
        let positional = self.is_indirect_call_site(call_eid, callee);
        if targets.is_empty()
            && let Some(val) = self.try_prelude_sanitizer(
                call_eid,
                callee,
                &joined_args,
                in_cs,
                violations.is_some(),
            )
        {
            self.cur_call_eid = prev_call;
            return val;
        }
        let call_span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
        self.check_call_sinks(
            callee,
            &targets,
            args,
            &arg_vals,
            positional,
            call_span,
            summaries,
            expr_vals,
            violations.as_deref_mut(),
        );
        let extra_pmask = self.record_callee_param_calls(
            call_eid,
            callee,
            &callee_val,
            targets.is_empty(),
            args,
            &arg_vals,
            param_paths,
            call_chains,
            expr_vals,
        );
        let mut tv = self.dispatch_call_targets(
            call_eid,
            callee,
            &callee_val,
            &targets,
            args,
            &arg_vals,
            positional,
            &joined_args,
            in_cs,
            summaries,
            param_paths,
            call_chains,
            expr_vals,
            closure_envs,
            violations,
        );
        tv.param_mask.union_assign(&extra_pmask);
        self.cur_call_eid = prev_call;
        tv
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "call target dispatcher routes unresolved or resolved callees with summaries and"
    )]
    fn dispatch_call_targets(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        callee_val: &TaintVal,
        targets: &[u32],
        args: &[CallArg],
        arg_vals: &[TaintVal],
        positional: bool,
        joined_args: &TaintVal,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if targets.is_empty() {
            return self.eval_unresolved_call_taint(
                call_eid,
                callee,
                callee_val,
                args,
                arg_vals,
                joined_args,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations,
            );
        }
        self.apply_resolved_callees(
            call_eid,
            Some(callee),
            callee_val,
            targets,
            None,
            args,
            arg_vals,
            0,
            positional,
            Span::synthetic(),
            in_cs,
            summaries,
            param_paths,
            call_chains,
            expr_vals,
            closure_envs,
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
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &CallChainMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let prev_call = self.cur_call_eid.replace(call_eid);
        let recv_val = self.live_val(receiver, expr_vals);
        let arg_vals = self.collect_arg_vals(call_eid, args, locals, expr_vals);
        let mname = self.interner.resolve(method).unwrap_or("");
        let targets = self.resolve_method_targets(call_eid, method, &recv_val, args, &arg_vals);

        self.check_method_sink_if_needed(
            call_eid,
            mname,
            &targets,
            receiver,
            &recv_val,
            args,
            &arg_vals,
            summaries,
            expr_vals,
            violations.as_deref_mut(),
        );
        let res = if !targets.is_empty() {
            let mut full_args = Vec::with_capacity(arg_vals.len() + 1);
            full_args.push(recv_val);
            full_args.extend(arg_vals);
            let recv_sp = self.ast.expr_span(receiver).unwrap_or_else(Span::synthetic);
            self.apply_resolved_callees(
                call_eid,
                None,
                &TaintVal::CLEAN,
                &targets,
                Some(receiver),
                args,
                &full_args,
                1,
                false,
                recv_sp,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations,
            )
        } else {
            self.eval_unresolved_method_taint(
                call_eid,
                mname,
                receiver,
                &recv_val,
                args,
                &arg_vals,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations,
            )
        };
        self.cur_call_eid = prev_call;
        res
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "callee application checks param taint contracts, counts sanitizer invocations, and"
    )]
    pub(super) fn apply_resolved_callees(
        &mut self,
        call_eid: ExprId,
        callee_expr: Option<ExprId>,
        callee_val: &TaintVal,
        targets: &[u32],
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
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

        let ctx = CalleeApplyCtx {
            call_eid,
            callee_expr,
            callee_val,
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            positional,
            recv_span,
            call_span,
            all_in_taint,
            all_in_secret,
            in_cs,
            summaries,
            param_paths,
            call_chains,
            expr_vals,
        };
        for &cn in targets {
            let single = self.apply_single_resolved_callee(
                &ctx,
                cn as usize,
                closure_envs,
                violations.as_deref_mut(),
            );
            out.join_in_place(&single);
        }
        out
    }

    fn apply_single_resolved_callee(
        &mut self,
        ctx: &CalleeApplyCtx<'_>,
        nid: usize,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let sum = ctx.summaries[nid];
        let (cb_ret, outer_ret) =
            self.eval_callee_callbacks_and_envs(ctx, nid, closure_envs, violations.as_deref_mut());
        if sum.is_sanitizer {
            return self.apply_sanitizer_callee(
                nid,
                &sum,
                ctx.all_in_taint,
                ctx.all_in_secret.join(cb_ret.secret).join(outer_ret.secret),
                ctx.in_cs,
                violations.is_some(),
            );
        }
        self.finish_non_sanitizer_callee(
            nid,
            &sum,
            ctx.callee_expr,
            ctx.callee_val,
            ctx.args,
            ctx.arg_vals,
            ctx.param_offset,
            ctx.positional,
            ctx.recv_span,
            ctx.call_span,
            ctx.all_in_secret,
            ctx.summaries,
            closure_envs,
            violations,
            &cb_ret,
            &outer_ret,
        )
    }

    fn eval_callee_callbacks_and_envs(
        &mut self,
        ctx: &CalleeApplyCtx<'_>,
        nid: usize,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> (TaintVal, TaintVal) {
        self.apply_callee_sink_demands(
            nid,
            ctx.args,
            ctx.arg_vals,
            ctx.param_offset,
            ctx.positional,
            ctx.recv_span,
            ctx.call_span,
            ctx.summaries,
            violations.as_deref_mut(),
        );
        let cb_ret = self.apply_callee_param_fn_calls(
            ctx.call_eid,
            nid,
            ctx.receiver_expr,
            ctx.args,
            ctx.arg_vals,
            ctx.param_offset,
            ctx.positional,
            ctx.recv_span,
            ctx.in_cs,
            ctx.summaries,
            ctx.param_paths,
            ctx.call_chains,
            ctx.expr_vals,
            closure_envs,
            violations.as_deref_mut(),
        );
        let outer_ret = self.eval_callee_outer_calls_if_any(ctx, nid, closure_envs, violations);
        self.record_returned_closure_env(
            ctx.call_eid,
            nid,
            ctx.callee_expr,
            ctx.receiver_expr,
            ctx.args,
            ctx.arg_vals,
            ctx.param_offset,
            ctx.positional,
            ctx.recv_span,
            ctx.summaries,
            closure_envs,
        );
        (cb_ret, outer_ret)
    }

    fn eval_callee_outer_calls_if_any(
        &mut self,
        ctx: &CalleeApplyCtx<'_>,
        nid: usize,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if !self
            .node_outer_param_fn_calls
            .get(nid)
            .is_some_and(|v| !v.is_empty())
        {
            return TaintVal::CLEAN;
        }
        let (slots, _) = self.build_mapped_slots(
            nid,
            ctx.call_eid,
            ctx.receiver_expr,
            ctx.args,
            ctx.arg_vals,
            ctx.param_offset,
            ctx.positional,
            ctx.recv_span,
            ctx.summaries,
            closure_envs,
        );
        self.apply_callee_outer_param_calls(
            nid,
            ctx.callee_expr,
            None,
            slots,
            ctx.call_span,
            ctx.in_cs,
            ctx.summaries,
            ctx.param_paths,
            ctx.call_chains,
            ctx.expr_vals,
            closure_envs,
            violations,
        )
    }
}
