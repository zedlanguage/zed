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
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sink_demand::{
    make_param_sink_violation, map_labels_to_meta_indices, map_sink_or_meta_slots,
    sink_slot_demands_clean,
};
use super::sink_nested::MAX_FIELD_PATH_DEPTH;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::{TaintViolation, make_param_violation};
use super::transfer::TaintVal;

/// Single argument inside a recorded call through a function-typed parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) taint: TaintSet,
}

/// Records that a callable invokes its parameter `fn_param` (directly when
/// `field_path` is empty, or via nested struct fields `(h.f)` / `(o.inner.f)`
/// when non-empty) with argument list `args`, preserving labels for canonical
/// slot assignment at caller sites (`O-B6`).
#[derive(Clone, Debug, PartialEq, Eq)]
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
        if let Some(list) = self.node_param_fn_calls.get_mut(nid)
            && !list.contains(&call)
        {
            list.push(call);
        }
    }

    /// Applies recorded [`ParamFnCall`] contracts of callee `callee_nid` when the
    /// caller supplies a sink, sink value, lambda, function-typed param, or callable.
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF sink dispatch maps receiver/args onto callee parameter-call sites and reports violations"
    )]
    pub(super) fn apply_callee_param_fn_calls(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        if self
            .node_param_fn_calls
            .get(callee_nid)
            .is_none_or(Vec::is_empty)
        {
            return;
        }
        let slots = self.build_mapped_slots(
            callee_nid,
            call_eid,
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            recv_span,
            summaries,
        );
        let calls = self.node_param_fn_calls[callee_nid].clone();
        for call in calls {
            self.dispatch_param_fn_call(
                &call,
                &slots,
                summaries,
                param_paths,
                expr_vals,
                violations.as_deref_mut(),
            );
        }
    }

    fn dispatch_param_fn_call(
        &mut self,
        call: &ParamFnCall,
        slots: &[MappedArgSlot],
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(&fn_slot) = slots.get(call.fn_param) else {
            return;
        };
        let resolved_args: Vec<(Option<SymId>, TaintVal, Option<ExprId>, Span)> = call
            .args
            .iter()
            .map(|a| gather_call_arg(a, slots, fn_slot.span))
            .collect();
        let labels: Vec<Option<SymId>> = resolved_args.iter().map(|a| a.0).collect();

        let mut sink_names = Vec::new();
        let mut fn_nodes = Vec::new();
        if call.field_path.is_empty() {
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
        }
    }

    fn maybe_forward_slot_call(
        &mut self,
        fn_slot: MappedArgSlot,
        callee_path: &[SymId],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        param_paths: &FastHashMap<DefId, (u64, Vec<SymId>)>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        let access = if let Some(e) = fn_slot.expr {
            self.extract_param_field_access(e, param_paths, expr_vals)
        } else if let Some(d) = fn_slot.pun_def {
            param_paths.get(&d).cloned().or_else(|| {
                (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
            })
        } else {
            (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
        };
        if let Some((pmask, mut prefix)) = access
            && pmask != 0
            && prefix.len() + callee_path.len() <= MAX_FIELD_PATH_DEPTH
        {
            prefix.extend_from_slice(callee_path);
            self.forward_param_fn_call(pmask, prefix, resolved_args);
        }
    }

    fn check_hof_sink_call(
        &mut self,
        sink_name: &str,
        labels: &[Option<SymId>],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(rule) = self.config.find_sink(sink_name, false).cloned() else {
            return;
        };
        let decl_nid = self.find_sink_decl_nid_by_name(sink_name);
        let slot_indices = map_sink_or_meta_slots(
            decl_nid.and_then(|i| self.nodes.get(i)),
            &rule,
            self.interner,
            labels,
            0,
        );
        for (k, &(lbl_opt, data_tv, data_expr, data_span)) in resolved_args.iter().enumerate() {
            let slot = slot_indices[k];
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            if sink_slot_demands_clean(&rule, decl_meta, self.interner, slot, lbl_opt, 0) {
                let (tv, sp) = self.sink_slot_val(&rule, data_expr, data_tv, data_span, expr_vals);
                self.record_and_report_sink(&rule, slot, tv, sp, violations.as_deref_mut());
            }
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

    fn check_hof_target_contract(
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
        if pidx < 64 && (sum.param_sink_mask >> pidx) & 1 != 0 {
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
        if let Some(vs) = violations
            && let Some(param) = self.nodes[tid].params.get(pidx)
            && let Some(max_t) = param.declared_taint
        {
            let actual = data_tv.effective();
            if !self.lattice.le(actual, max_t) {
                vs.push(make_param_violation(
                    &self.nodes[tid].name,
                    pidx,
                    actual,
                    max_t,
                    data_span,
                    param.span,
                    &self.lattice,
                ));
            }
        }
    }
}

fn gather_call_arg(
    arg: &ParamFnCallArg,
    slots: &[MappedArgSlot],
    default_span: Span,
) -> (Option<SymId>, TaintVal, Option<ExprId>, Span) {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut expr = None;
    let mut span = default_span;
    for p in 0..64 {
        if (arg.param_mask >> p) & 1 != 0
            && let Some(&slot) = slots.get(p)
        {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    (arg.label, tv, expr, span)
}

pub(super) fn is_non_flow_leaf(expr: Option<&Expr>) -> bool {
    matches!(
        expr,
        None | Some(
            Expr::Int(_)
                | Expr::Rat(_)
                | Expr::Float(_)
                | Expr::String(_)
                | Expr::Bool(_)
                | Expr::Atom(_)
                | Expr::This
                | Expr::Unary { .. }
                | Expr::Binary { .. }
                | Expr::Range { .. }
                | Expr::StringInterp { .. }
                | Expr::Is { .. }
                | Expr::ParBool { .. }
                | Expr::Display(_)
                | Expr::Error
        )
    )
}
