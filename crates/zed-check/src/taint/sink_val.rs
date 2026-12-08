//! Interprocedural higher-order function parameter-call recording and canonical
//! contract dispatch (`design/04-04 §6.1`).
//!
//! Preserves argument labels on recorded parameter-function calls (`f(tag: "t", x)`,
//! `x.f(...)`) so canonical named-before-positional slot assignment executes
//! against each caller's concrete sink, user wrapper, or lambda declaration.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::closure_env::{ClosureEnvMap, ParamFnCall, ParamFnCallArg};
use super::hof_carry::gather_call_arg;
pub(super) use super::hof_carry::is_non_flow_leaf;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

impl TaintBuilder<'_> {
    /// Records direct or struct-field calls through a parameter value
    /// (`f(x)`, `(h.f)(x)`, `{ local cb = h.f; cb(x) }`).
    pub(super) fn record_param_fn_call(
        &mut self,
        callee_pmask: u64,
        field_path: Vec<SymId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows || callee_pmask == 0 {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let call_args: Vec<ParamFnCallArg> = args
            .iter()
            .enumerate()
            .map(|(pos, _)| {
                let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
                ParamFnCallArg {
                    label: None,
                    param_mask: av.param_mask,
                    taint: av.effective(),
                }
            })
            .collect();
        for fn_param in 0..64 {
            if (callee_pmask >> fn_param) & 1 != 0 {
                self.push_param_fn_call(
                    cur_nid as usize,
                    ParamFnCall {
                        fn_param,
                        field_path: field_path.clone(),
                        args: call_args.clone(),
                    },
                );
            }
        }
    }

    /// Records a synthetic call through a parameter or struct-parameter field
    /// (used by interprocedural collection HOFs `xs.map(f)` / `xs.map(h.f)`).
    pub(super) fn record_synthetic_param_fn_call(
        &mut self,
        callee_pmask: u64,
        field_path: Vec<SymId>,
        call_args: &[ParamFnCallArg],
    ) {
        if !self.record_flows || callee_pmask == 0 {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        for fn_param in 0..64 {
            if (callee_pmask >> fn_param) & 1 != 0 {
                self.push_param_fn_call(
                    cur_nid as usize,
                    ParamFnCall {
                        fn_param,
                        field_path: field_path.clone(),
                        args: call_args.to_vec(),
                    },
                );
            }
        }
    }

    /// Returns `true` iff `call_eid` is a UFCS method call (not bound to a
    /// `Decl::Method`) whose method name matches an enclosing parameter.
    pub(super) fn is_param_ufcs_call(&self, call_eid: ExprId, method: SymId) -> bool {
        let selected_is_method = self
            .selected_calls
            .and_then(|s| s.get(call_eid.0))
            .and_then(|d| self.resolved.def(*d))
            .is_some_and(|info| matches!(info.kind, zed_resolve::DefKind::Method { .. }));
        !selected_is_method
            && self.cur_eval_nid.is_some_and(|nid| {
                self.nodes[nid as usize]
                    .params
                    .iter()
                    .any(|p| p.name == method)
            })
    }

    /// Records UFCS method calls where the method name matches a parameter (`x.f(...)`).
    pub(super) fn record_param_ufcs_call(
        &mut self,
        method: SymId,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let Some(fn_param) = self.nodes[cur_nid as usize]
            .params
            .iter()
            .position(|p| p.name == method)
        else {
            return;
        };
        let mut call_args = Vec::with_capacity(args.len() + 1);
        call_args.push(ParamFnCallArg {
            label: None,
            param_mask: recv_val.param_mask,
            taint: recv_val.effective(),
        });
        for (pos, _) in args.iter().enumerate() {
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            call_args.push(ParamFnCallArg {
                label: None,
                param_mask: av.param_mask,
                taint: av.effective(),
            });
        }
        self.push_param_fn_call(
            cur_nid as usize,
            ParamFnCall {
                fn_param,
                field_path: Vec::new(),
                args: call_args,
            },
        );
    }

    pub(super) fn push_param_fn_call(&mut self, nid: usize, call: ParamFnCall) {
        if let Some(seen) = self.node_param_fn_seen.get_mut(nid)
            && seen.insert(call.clone())
            && let Some(list) = self.node_param_fn_calls.get_mut(nid)
        {
            list.push(call);
        }
    }

    /// Applies recorded [`ParamFnCall`] contracts of callee `callee_nid` (and
    /// any omitted parameter defaults) and returns the joined callback output
    /// taint for callbacks flowing to the callee's return (`G-B6`).
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF sink dispatch maps receiver/args onto callee parameter-call sites, joins return taint, and reports violations"
    )]
    pub(super) fn apply_callee_param_fn_calls(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        callee_sum: &TaintSummary,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let has_callee = self
            .node_param_fn_calls
            .get(callee_nid)
            .is_some_and(|v| !v.is_empty());
        let has_default = self.nodes[callee_nid].params.iter().any(|p| {
            p.default_nid.is_some_and(|d| {
                self.node_param_fn_calls
                    .get(d as usize)
                    .is_some_and(|v| !v.is_empty())
            })
        });
        if !has_callee && !has_default {
            return TaintVal::CLEAN;
        }
        let (slots, supplied) = self.build_mapped_slots(
            callee_nid,
            call_eid,
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            positional,
            recv_span,
            summaries,
            closure_envs,
        );
        let mut ret_out = TaintVal::CLEAN;
        let calls = self.node_param_fn_calls[callee_nid].clone();
        for call in calls {
            let flows_ret = callee_sum.param_flows_to_return(call.fn_param);
            ret_out = ret_out.join(self.dispatch_param_fn_call(
                &call,
                &slots,
                flows_ret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        if has_default {
            ret_out = ret_out.join(self.dispatch_omitted_default_param_calls(
                callee_nid,
                callee_sum,
                &slots,
                &supplied,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations,
            ));
        }
        ret_out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches recorded parameter calls inside omitted default expressions"
    )]
    fn dispatch_omitted_default_param_calls(
        &mut self,
        callee_nid: usize,
        callee_sum: &TaintSummary,
        slots: &[MappedArgSlot],
        supplied: &[bool],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut ret_out = TaintVal::CLEAN;
        let defaults: Vec<(usize, u32)> = self.nodes[callee_nid]
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (i < supplied.len() && !supplied[i])
                    .then_some(p.default_nid)
                    .flatten()
                    .map(|d| (i, d))
            })
            .collect();
        for (pidx, dnid) in defaults {
            let dcalls = self.node_param_fn_calls[dnid as usize].clone();
            let flows_ret = callee_sum.param_flows_to_return(pidx);
            for call in dcalls {
                ret_out = ret_out.join(self.dispatch_param_fn_call(
                    &call,
                    slots,
                    flows_ret,
                    in_cs,
                    summaries,
                    param_paths,
                    expr_vals,
                    closure_envs,
                    violations.as_deref_mut(),
                ));
            }
        }
        ret_out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches recorded parameter calls across matching slots and joins callback return taint"
    )]
    pub(super) fn dispatch_param_fn_call(
        &mut self,
        call: &ParamFnCall,
        slots: &[MappedArgSlot],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        self.dispatch_param_fn_call_at(
            call,
            slots,
            flows_ret,
            in_cs,
            summaries,
            param_paths,
            expr_vals,
            closure_envs,
            0,
            violations,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "depth-bounded dispatcher resolves matching parameter slots and joins callback return taint"
    )]
    pub(super) fn dispatch_param_fn_call_at(
        &mut self,
        call: &ParamFnCall,
        slots: &[MappedArgSlot],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let range = if call.fn_param == 63 {
            63..slots.len()
        } else if call.fn_param < slots.len() {
            call.fn_param..(call.fn_param + 1)
        } else {
            return TaintVal::CLEAN;
        };
        let mut out = TaintVal::CLEAN;
        for fn_slot in &slots[range] {
            let resolved_args: Vec<(Option<SymId>, TaintVal, Option<ExprId>, Span)> = call
                .args
                .iter()
                .map(|a| gather_call_arg(a, slots, fn_slot.span))
                .collect();
            out = out.join(self.dispatch_resolved_param_fn_slot(
                call,
                fn_slot,
                &resolved_args,
                flows_ret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                depth,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches a concrete mapped callee slot against sinks, wrappers, closure envs, and forwarded HOF chains"
    )]
    pub(super) fn dispatch_resolved_param_fn_slot(
        &mut self,
        call: &ParamFnCall,
        fn_slot: &MappedArgSlot,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let labels: Vec<Option<SymId>> = vec![None; resolved_args.len()];

        let mut sink_names = Vec::new();
        let mut fn_nodes = Vec::new();
        if call.field_path.is_empty() && fn_slot.src_path.is_empty() {
            self.collect_slot_sinks(fn_slot, &mut sink_names);
            self.collect_slot_fn_targets(fn_slot, &mut fn_nodes);
        } else {
            self.collect_slot_path_flows(fn_slot, &call.field_path, &mut sink_names, &mut fn_nodes);
        }
        for sink_name in &sink_names {
            self.check_hof_sink_call(
                sink_name,
                &labels,
                resolved_args,
                fn_slot.span,
                summaries,
                expr_vals,
                violations.as_deref_mut(),
            );
        }
        if self.record_flows {
            self.maybe_forward_slot_call(
                fn_slot,
                &call.field_path,
                resolved_args,
                param_paths,
                expr_vals,
            );
        }
        let slot_env_proj = fn_slot
            .carried_env
            .as_deref()
            .or_else(|| self.lookup_closure_env(closure_envs, fn_slot.expr, fn_slot.pun_def))
            .map(|ce| {
                let mut combined = fn_slot.src_path.clone();
                combined.extend_from_slice(&call.field_path);
                ce.project_path(&combined)
            })
            .filter(|e| !e.is_empty());
        let mut cb_ret = TaintVal::CLEAN;
        for target_nid in fn_nodes {
            if sink_names
                .iter()
                .any(|s| s == &self.nodes[target_nid as usize].name)
            {
                continue;
            }
            cb_ret = cb_ret.join(self.dispatch_param_fn_target(
                target_nid as usize,
                fn_slot,
                slot_env_proj.as_ref(),
                &labels,
                resolved_args,
                flows_ret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                depth,
                violations.as_deref_mut(),
            ));
        }
        cb_ret
    }
}
