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
use super::hof_carry::gather_call_arg;
pub(super) use super::hof_carry::is_non_flow_leaf;
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_nested::MAX_FIELD_PATH_DEPTH;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

/// Single argument inside a recorded call through a function-typed parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) taint: TaintSet,
}

/// Records that a callable invokes its parameter `fn_param` (directly when
/// `field_path` is empty, or via nested struct fields `(h.f)` / `(o.inner.f)`
/// when non-empty) with argument list `args`, preserving labels for canonical
/// slot assignment at caller sites (`O-B6`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCall {
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<ParamFnCallArg>,
}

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
            .map(|(pos, arg)| {
                let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
                ParamFnCallArg {
                    label: arg.label,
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
        for (pos, arg) in args.iter().enumerate() {
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            call_args.push(ParamFnCallArg {
                label: arg.label,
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

    fn push_param_fn_call(&mut self, nid: usize, call: ParamFnCall) {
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
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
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
            recv_span,
            summaries,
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
    fn dispatch_param_fn_call(
        &mut self,
        call: &ParamFnCall,
        slots: &[MappedArgSlot],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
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
            out = out.join(self.dispatch_param_fn_slot(
                call,
                fn_slot,
                slots,
                flows_ret,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches a concrete mapped callee slot against sinks, wrappers, and forwarded HOF chains"
    )]
    fn dispatch_param_fn_slot(
        &mut self,
        call: &ParamFnCall,
        fn_slot: &MappedArgSlot,
        slots: &[MappedArgSlot],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let resolved_args: Vec<(Option<SymId>, TaintVal, Option<ExprId>, Span)> = call
            .args
            .iter()
            .map(|a| gather_call_arg(a, slots, fn_slot.span))
            .collect();
        let labels: Vec<Option<SymId>> = resolved_args.iter().map(|a| a.0).collect();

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
                &resolved_args,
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
                &resolved_args,
                param_paths,
                expr_vals,
            );
        }
        let mut cb_ret = TaintVal::CLEAN;
        for target_nid in fn_nodes {
            if sink_names
                .iter()
                .any(|s| s == &self.nodes[target_nid as usize].name)
            {
                continue;
            }
            self.check_hof_target_contract(
                target_nid as usize,
                &labels,
                &resolved_args,
                summaries,
                violations.as_deref_mut(),
            );
            if flows_ret {
                cb_ret = cb_ret.join(self.eval_hof_callback_ret_val(
                    target_nid as usize,
                    &labels,
                    &resolved_args,
                    in_cs,
                    summaries,
                ));
            }
        }
        cb_ret
    }

    fn maybe_forward_slot_call(
        &mut self,
        fn_slot: &MappedArgSlot,
        callee_path: &[SymId],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        let access = if let Some(e) = fn_slot.expr {
            self.extract_param_field_access(e, param_paths, expr_vals)
        } else if let Some(d) = fn_slot.pun_def {
            param_paths
                .get(&d)
                .map(|b| (b.pmask, b.prefix.clone()))
                .or_else(|| {
                    (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
                })
        } else {
            (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
        };
        if let Some((pmask, mut prefix)) = access
            && pmask != 0
            && prefix.len() + fn_slot.src_path.len() + callee_path.len() <= MAX_FIELD_PATH_DEPTH
        {
            prefix.extend_from_slice(&fn_slot.src_path);
            prefix.extend_from_slice(callee_path);
            self.forward_param_fn_call(pmask, prefix, resolved_args);
        }
    }

    fn forward_param_fn_call(
        &mut self,
        fn_pmask: u64,
        field_path: Vec<SymId>,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
    ) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let fwd_args: Vec<ParamFnCallArg> = resolved_args
            .iter()
            .map(|&(label, tv, _, _)| ParamFnCallArg {
                label,
                param_mask: tv.param_mask,
                taint: tv.effective(),
            })
            .collect();
        for caller_fn_param in 0..64 {
            if (fn_pmask >> caller_fn_param) & 1 != 0 {
                self.push_param_fn_call(
                    cur_nid as usize,
                    ParamFnCall {
                        fn_param: caller_fn_param,
                        field_path: field_path.clone(),
                        args: fwd_args.clone(),
                    },
                );
            }
        }
    }
}
