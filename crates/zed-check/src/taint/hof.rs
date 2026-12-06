//! Higher-order collection combinators, infix callable evaluation, named-argument
//! parameter mapping, local closure/sink alias tracking, and punned identifier
//! taint lookup (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sinks::{TaintViolation, make_param_violation, make_sink_violation};
use super::transfer::{TaintVal, extract_secret_subset, is_domain_taint_method};

impl TaintBuilder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF evaluator maps fold/map/where arguments, checks named fn/sink callbacks, and propagates secrets"
    )]
    pub(super) fn eval_collection_hof(
        &mut self,
        mname: &str,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        in_cs: bool,
        summaries: &[TaintSummary],
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let (cb_idx, cb_target) = self.find_hof_callback(args);
        let extra_val = arg_vals
            .iter()
            .enumerate()
            .filter(|&(i, _)| Some(i) != cb_idx)
            .fold(TaintVal::CLEAN, |acc, (_, &v)| acc.join(v));
        let cb_arg_taints = hof_callback_arg_taints(mname, recv_val.val, extra_val.effective());
        let carried_secret = recv_val.secret.join(extra_val.secret);

        let Some(target) = cb_target else {
            return arg_vals.iter().copied().fold(recv_val, TaintVal::join);
        };
        match target {
            HofCallback::Sink { name, span } => self.eval_hof_sink_cb(
                &name,
                span,
                recv_val,
                extra_val,
                &cb_arg_taints,
                carried_secret,
                violations,
            ),
            HofCallback::Node {
                nid,
                lam_eid,
                arg_span,
            } => self.eval_hof_node_cb(
                mname,
                nid,
                lam_eid,
                arg_span,
                recv_val,
                extra_val,
                &cb_arg_taints,
                carried_secret,
                in_cs,
                summaries,
                violations,
            ),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "sink callback checker validates clean argument slots and preserves receiver taint"
    )]
    fn eval_hof_sink_cb(
        &mut self,
        name: &str,
        span: Span,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let demanded = self.config.find_sink(name, false).is_some_and(|sink| {
            (0..cb_arg_taints.len()).any(|slot| sink.demands_clean_arg(slot, None))
        });
        if demanded {
            self.record_sink_demand(recv_val);
            self.record_sink_demand(extra_val);
        }
        if let Some(sink) = self.config.find_sink(name, false)
            && let Some(vs) = violations
        {
            for (slot, &actual) in cb_arg_taints.iter().enumerate() {
                if sink.demands_clean_arg(slot, None) && !self.lattice.le(actual, TaintSet::CLEAN) {
                    vs.push(make_sink_violation(sink, slot, actual, span, &self.lattice));
                }
            }
        }
        TaintVal {
            val: recv_val.val.join(extra_val.effective()),
            domain: recv_val.domain.join(extra_val.domain),
            secret: carried_secret,
            param_mask: recv_val.param_mask | extra_val.param_mask,
            outer_owner: recv_val.outer_owner.or(extra_val.outer_owner),
            outer_pmask: recv_val.outer_pmask | extra_val.outer_pmask,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "node callback evaluator records lambda param taint, enforces sanitizer/param contracts, and propagates summaries"
    )]
    fn eval_hof_node_cb(
        &mut self,
        mname: &str,
        nid: usize,
        lam_eid: Option<ExprId>,
        arg_span: Span,
        recv_val: TaintVal,
        extra_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if let Some(eid) = lam_eid
            && self.record_flows
        {
            for (slot, &t) in cb_arg_taints.iter().enumerate() {
                self.record_lambda_param_taint(eid, slot, t);
            }
        }
        let cb = summaries[nid];
        let flows = [recv_val, extra_val];
        let vs_demand = violations.as_deref_mut();
        self.apply_hof_callback_sink_demands(nid, &cb, flows, cb_arg_taints, arg_span, vs_demand);
        if cb.is_sanitizer {
            return self.eval_hof_sanitizer_cb(
                nid,
                cb,
                recv_val,
                cb_arg_taints,
                carried_secret,
                in_cs,
                violations.is_some(),
            );
        }
        if lam_eid.is_none()
            && let Some(vs) = violations
        {
            self.check_hof_fn_param_bounds(nid, cb_arg_taints, arg_span, vs);
        }
        let cb_out_taint = cb.apply_to_args(cb_arg_taints);
        let mut cb_pmask = hof_callback_pmask(mname, &cb, recv_val, extra_val);
        let mut outer_owner = recv_val.outer_owner.or(extra_val.outer_owner);
        let mut outer_pmask = recv_val.outer_pmask | extra_val.outer_pmask;
        if let Some((cap_owner, cap_mask)) = self.node_captured_pmask.get(nid).copied().flatten() {
            if self.cur_eval_nid == Some(cap_owner) {
                cb_pmask |= cap_mask;
            } else if outer_owner.is_none() || outer_owner == Some(cap_owner) {
                outer_owner = Some(cap_owner);
                outer_pmask |= cap_mask;
            }
        }
        if is_domain_taint_method(mname) {
            return TaintVal {
                val: recv_val.val,
                domain: recv_val.domain.join(cb_out_taint).join(cb.domain_taint),
                secret: carried_secret.join(cb.secret_taint),
                param_mask: recv_val.param_mask | cb_pmask,
                outer_owner,
                outer_pmask,
            };
        }
        TaintVal {
            val: cb_out_taint,
            domain: recv_val.domain.join(cb.domain_taint).join(extra_val.domain),
            secret: carried_secret.join(cb.secret_taint),
            param_mask: cb_pmask,
            outer_owner,
            outer_pmask,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "sanitizer callback accounts invocation, lowers value taint, and preserves cryptosafe secret"
    )]
    fn eval_hof_sanitizer_cb(
        &mut self,
        nid: usize,
        cb: TaintSummary,
        recv_val: TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        count_use: bool,
    ) -> TaintVal {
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
            val: out_t,
            domain: recv_val.domain,
            secret: sec,
            param_mask: 0,
            outer_owner: None,
            outer_pmask: 0,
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
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let lhs_val = self.live_val(lhs, expr_vals);
        let rhs_val = self.live_val(rhs, expr_vals);
        let arg_vals = [lhs_val, rhs_val];
        let lhs_sp = self.ast.expr_span(lhs).unwrap_or_else(Span::synthetic);
        let rhs_sp = self.ast.expr_span(rhs).unwrap_or_else(Span::synthetic);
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
        if let Some(name) = self.interner.resolve(op) {
            if let Some(sink) = self.config.find_sink(name, false).cloned() {
                let vs = violations.as_deref_mut();
                self.check_sink_call(&sink, &synth_args, &arg_vals, expr_vals, vs);
            }
            if is_builtin_or_unresolved_callee(self.resolved, eid)
                && self.config.is_prelude_sanitizer(name)
            {
                let joined = lhs_val.join(rhs_val);
                if violations.is_some() {
                    let sp = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                    self.record_prelude_sanitizer_use(name, sp, joined.effective());
                }
                let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                    joined.secret
                } else {
                    TaintSet::CLEAN
                };
                return TaintVal::from_set(TaintSet::CLEAN, sec);
            }
        }
        let mut targets = Vec::new();
        self.resolve_call_nodes(eid, None, &mut targets);
        if targets.is_empty() {
            return lhs_val.join(rhs_val);
        }
        self.apply_resolved_callees(
            &targets,
            None,
            &synth_args,
            &arg_vals,
            0,
            Span::synthetic(),
            in_cs,
            summaries,
            expr_vals,
            violations,
        )
    }

    fn find_hof_callback(&self, args: &[CallArg]) -> (Option<usize>, Option<HofCallback>) {
        for (idx, arg) in args.iter().enumerate() {
            let Some(v) = arg.value else {
                continue;
            };
            if let Some(sink_name) = self.lookup_sink_for_callee(v, false) {
                return (
                    Some(idx),
                    Some(HofCallback::Sink {
                        name: sink_name,
                        span: arg.span,
                    }),
                );
            }
            if let Some(Expr::Lambda { .. }) = self.ast.expr(v)
                && let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(v))
            {
                return (
                    Some(idx),
                    Some(HofCallback::Node {
                        nid: lnid as usize,
                        lam_eid: Some(v),
                        arg_span: arg.span,
                    }),
                );
            }
            if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(v) {
                if let Some(&dnid) = self.node_idx.get(&TaintNodeKey::Def(*d)) {
                    return (
                        Some(idx),
                        Some(HofCallback::Node {
                            nid: dnid as usize,
                            lam_eid: None,
                            arg_span: arg.span,
                        }),
                    );
                }
                if let Some(aliased) = self.local_fn_aliases.get(d)
                    && let Some(&nid) = aliased.first()
                {
                    let lam_eid = match self.nodes[nid as usize].key {
                        TaintNodeKey::Lambda(e) => Some(e),
                        TaintNodeKey::Def(_) | TaintNodeKey::TopDecl(_) => None,
                    };
                    return (
                        Some(idx),
                        Some(HofCallback::Node {
                            nid: nid as usize,
                            lam_eid,
                            arg_span: arg.span,
                        }),
                    );
                }
            }
        }
        (None, None)
    }

    fn check_hof_fn_param_bounds(
        &self,
        nid: usize,
        cb_arg_taints: &[TaintSet],
        arg_span: Span,
        violations: &mut Vec<TaintViolation>,
    ) {
        let meta = &self.nodes[nid];
        for (pidx, &actual) in cb_arg_taints.iter().enumerate() {
            let Some(param) = meta.params.get(pidx) else {
                continue;
            };
            let Some(max_t) = param.declared_taint else {
                continue;
            };
            if !self.lattice.le(actual, max_t) {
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
    }
}

enum HofCallback {
    Node {
        nid: usize,
        lam_eid: Option<ExprId>,
        arg_span: Span,
    },
    Sink {
        name: String,
        span: Span,
    },
}

fn hof_callback_arg_taints(mname: &str, recv: TaintSet, extra: TaintSet) -> Vec<TaintSet> {
    match mname {
        "fold" | "foldl" | "scan" => vec![extra, recv],
        "foldr" => vec![recv, extra],
        "reduce" => vec![recv, recv],
        _ => vec![recv],
    }
}

fn hof_callback_pmask(
    mname: &str,
    cb: &TaintSummary,
    recv_val: TaintVal,
    extra_val: TaintVal,
) -> u64 {
    match mname {
        "fold" | "foldl" | "scan" => {
            let mut m = 0u64;
            if cb.param_flows_to_return(0) {
                m |= extra_val.param_mask;
            }
            if cb.param_flows_to_return(1) {
                m |= recv_val.param_mask;
            }
            m
        }
        "foldr" => {
            let mut m = 0u64;
            if cb.param_flows_to_return(0) {
                m |= recv_val.param_mask;
            }
            if cb.param_flows_to_return(1) {
                m |= extra_val.param_mask;
            }
            m
        }
        _ => {
            if cb.param_flows_to_return(0) || cb.param_flows_to_return(1) {
                recv_val.param_mask
            } else {
                0
            }
        }
    }
}
