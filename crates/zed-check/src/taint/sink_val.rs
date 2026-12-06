//! Canonical named-before-positional call-argument slot mapping and
//! interprocedural higher-order sink/callable parameter flow (`design/04-04 §6.1`).
//!
//! Ensures:
//! - Mixed named and positional arguments bind labeled slots first and fill
//!   remaining unbound parameter slots left-to-right (matching `crate::calls`),
//!   preventing `sqlQuery(params: p, u)` or `run_sql(params: p, u)` bypasses.
//! - User-defined higher-order functions (`apply(f, x) = f(x)`, `f.apply(x)`,
//!   transitive `apply2(g, y) = apply(g, y)`) propagate clean-sink and
//!   parameter-bound demands when invoked with builtin or custom sinks.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sink_demand::{make_param_sink_violation, map_call_arg_param_indices};
use super::sinks::{TaintSinkRule, TaintViolation, make_param_violation};
use super::transfer::TaintVal;

/// Records that a callable invokes its parameter `fn_param` with argument slot
/// `arg_slot` / label `arg_label` carrying data from caller parameters in
/// `arg_param_mask` and direct taint `arg_taint`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParamFnCallSite {
    pub(super) fn_param: usize,
    pub(super) arg_slot: usize,
    pub(super) arg_label: Option<SymId>,
    pub(super) arg_param_mask: u64,
    pub(super) arg_taint: TaintSet,
}

#[derive(Clone, Copy)]
struct MappedArgSlot {
    expr: Option<ExprId>,
    val: TaintVal,
    span: Span,
}

impl TaintBuilder<'_> {
    /// Records direct calls through a parameter value (`f(x)` or `{ local g = f; g(x) }`).
    pub(super) fn record_param_fn_call(
        &mut self,
        callee_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows || callee_val.param_mask == 0 {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let mut next_pos = 0usize;
        let mut arg_slots = Vec::with_capacity(args.len());
        for (pos, arg) in args.iter().enumerate() {
            let slot = if arg.label.is_none() {
                let s = next_pos;
                next_pos += 1;
                s
            } else {
                pos
            };
            arg_slots.push((
                slot,
                arg.label,
                arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN),
            ));
        }
        for fn_param in 0..64 {
            if (callee_val.param_mask >> fn_param) & 1 == 0 {
                continue;
            }
            for &(arg_slot, arg_label, av) in &arg_slots {
                self.push_param_fn_site(
                    cur_nid as usize,
                    ParamFnCallSite {
                        fn_param,
                        arg_slot,
                        arg_label,
                        arg_param_mask: av.param_mask,
                        arg_taint: av.effective(),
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

    /// Records UFCS method calls where the method name matches a parameter (`x.f()`).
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
        self.push_param_fn_site(
            cur_nid as usize,
            ParamFnCallSite {
                fn_param,
                arg_slot: 0,
                arg_label: None,
                arg_param_mask: recv_val.param_mask,
                arg_taint: recv_val.effective(),
            },
        );
        let mut next_pos = 1usize;
        for (pos, arg) in args.iter().enumerate() {
            let slot = if arg.label.is_none() {
                let s = next_pos;
                next_pos += 1;
                s
            } else {
                pos + 1
            };
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            self.push_param_fn_site(
                cur_nid as usize,
                ParamFnCallSite {
                    fn_param,
                    arg_slot: slot,
                    arg_label: arg.label,
                    arg_param_mask: av.param_mask,
                    arg_taint: av.effective(),
                },
            );
        }
    }

    fn push_param_fn_site(&mut self, nid: usize, site: ParamFnCallSite) {
        if let Some(list) = self.node_param_fn_calls.get_mut(nid)
            && !list.contains(&site)
        {
            list.push(site);
        }
    }

    /// Applies `ParamFnCallSite` contracts of callee `callee_nid` when the caller
    /// passes a sink, sink alias, function-typed parameter, or demanding callable.
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF sink dispatch maps receiver/args onto callee parameter-call sites and reports violations"
    )]
    pub(super) fn apply_callee_param_fn_calls(
        &mut self,
        callee_nid: usize,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        summaries: &[TaintSummary],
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
        let slots = build_mapped_slots(
            &self.nodes[callee_nid],
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            recv_span,
        );
        let sites = self.node_param_fn_calls[callee_nid].clone();
        for site in sites {
            let Some(&fn_slot) = slots.get(site.fn_param) else {
                continue;
            };
            let (data_tv, data_expr, data_span) = gather_site_data_arg(&site, &slots, fn_slot.span);
            if let Some(fe) = fn_slot.expr
                && let Some(sink_name) = self.lookup_sink_for_callee(fe, false)
                && let Some(rule) = self.config.find_sink(&sink_name, false).cloned()
            {
                let lbl = site.arg_label.and_then(|s| self.interner.resolve(s));
                if rule.demands_clean_arg(site.arg_slot, lbl) {
                    let (tv, sp) =
                        self.sink_slot_val(&rule, data_expr, data_tv, data_span, expr_vals);
                    self.record_and_report_sink(
                        &rule,
                        site.arg_slot,
                        tv,
                        sp,
                        violations.as_deref_mut(),
                    );
                }
                continue;
            }
            if self.record_flows && fn_slot.val.param_mask != 0 {
                self.forward_param_fn_site(fn_slot.val.param_mask, &site, data_tv);
            }
            if let Some(fe) = fn_slot.expr {
                self.check_hof_passed_fn_contract(
                    fe,
                    site.arg_slot,
                    data_tv,
                    data_span,
                    summaries,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    fn forward_param_fn_site(&mut self, fn_pmask: u64, site: &ParamFnCallSite, data_tv: TaintVal) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        for caller_fn_param in 0..64 {
            if (fn_pmask >> caller_fn_param) & 1 != 0 {
                self.push_param_fn_site(
                    cur_nid as usize,
                    ParamFnCallSite {
                        fn_param: caller_fn_param,
                        arg_slot: site.arg_slot,
                        arg_label: site.arg_label,
                        arg_param_mask: data_tv.param_mask,
                        arg_taint: data_tv.effective(),
                    },
                );
            }
        }
    }

    fn check_hof_passed_fn_contract(
        &mut self,
        fn_expr: ExprId,
        arg_slot: usize,
        data_tv: TaintVal,
        data_span: Span,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mut fn_nodes = Vec::new();
        self.resolve_call_nodes(fn_expr, Some(fn_expr), &mut fn_nodes);
        for target_nid in fn_nodes {
            let tid = target_nid as usize;
            let sum = summaries[tid];
            if arg_slot < 64 && (sum.param_sink_mask >> arg_slot) & 1 != 0 {
                self.record_sink_demand(data_tv);
                let actual = data_tv.effective();
                if !matches!(self.nodes[tid].key, TaintNodeKey::Lambda(_))
                    && let Some(vs) = violations.as_deref_mut()
                    && !self.lattice.le(actual, TaintSet::CLEAN)
                {
                    let meta = &self.nodes[tid];
                    let pspan = meta.params.get(arg_slot).map_or(meta.span, |p| p.span);
                    vs.push(make_param_sink_violation(
                        &meta.name,
                        arg_slot,
                        actual,
                        data_span,
                        pspan,
                        &self.lattice,
                    ));
                }
            }
            if let Some(vs) = violations.as_deref_mut()
                && !matches!(self.nodes[tid].key, TaintNodeKey::Lambda(_))
                && let Some(param) = self.nodes[tid].params.get(arg_slot)
                && let Some(max_t) = param.declared_taint
            {
                let actual = data_tv.effective();
                if !self.lattice.le(actual, max_t) {
                    vs.push(make_param_violation(
                        &self.nodes[tid].name,
                        arg_slot,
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

    /// Fail-closed default when an unresolved/external HOF receives a sink
    /// function value alongside tainted arguments (e.g. `ext_apply(mysink, u)`
    /// or UFCS `mysink.ext_apply(u)` / `u.ext_apply(mysink)`).
    pub(super) fn check_unresolved_hof_sink_args(
        &mut self,
        receiver: Option<(ExprId, TaintVal)>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mut operands: Vec<(Option<ExprId>, TaintVal, Span)> =
            Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some((recv_expr, recv_val)) = receiver {
            let sp = self
                .ast
                .expr_span(recv_expr)
                .unwrap_or_else(Span::synthetic);
            operands.push((Some(recv_expr), recv_val, sp));
        }
        for (i, arg) in args.iter().enumerate() {
            let av = arg_vals.get(i).copied().unwrap_or(TaintVal::CLEAN);
            operands.push((arg.value, av, arg.span));
        }
        let mut sink_arg: Option<(usize, TaintSinkRule)> = None;
        for (i, &(expr, _, _)) in operands.iter().enumerate() {
            if let Some(v) = expr
                && let Some(name) = self.lookup_sink_for_callee(v, false)
                && let Some(rule) = self.config.find_sink(&name, false).cloned()
            {
                sink_arg = Some((i, rule));
                break;
            }
        }
        let Some((sink_idx, rule)) = sink_arg else {
            return;
        };
        if !rule.demands_clean_arg(0, None) {
            return;
        }
        for (j, &(expr, av, span)) in operands.iter().enumerate() {
            if j == sink_idx {
                continue;
            }
            let (tv, sp) = self.sink_slot_val(&rule, expr, av, span, expr_vals);
            self.record_and_report_sink(&rule, 0, tv, sp, violations.as_deref_mut());
        }
    }
}

fn build_mapped_slots(
    meta: &CallableMeta,
    receiver_expr: Option<ExprId>,
    args: &[CallArg],
    arg_vals: &[TaintVal],
    param_offset: usize,
    recv_span: Span,
) -> Vec<MappedArgSlot> {
    let param_indices = map_call_arg_param_indices(meta, args, param_offset);
    let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
    let slot_count = meta.params.len().max(arg_vals.len()).max(max_idx);
    let mut slots = vec![
        MappedArgSlot {
            expr: None,
            val: TaintVal::CLEAN,
            span: recv_span,
        };
        slot_count
    ];
    for idx in 0..param_offset.min(arg_vals.len()) {
        slots[idx] = MappedArgSlot {
            expr: if idx == 0 { receiver_expr } else { None },
            val: arg_vals[idx],
            span: recv_span,
        };
    }
    for (pos, arg) in args.iter().enumerate() {
        let pidx = param_indices[pos];
        if pidx < slot_count
            && let Some(&av) = arg_vals.get(pos + param_offset)
        {
            slots[pidx] = MappedArgSlot {
                expr: arg.value,
                val: av,
                span: arg.span,
            };
        }
    }
    slots
}

fn gather_site_data_arg(
    site: &ParamFnCallSite,
    slots: &[MappedArgSlot],
    default_span: Span,
) -> (TaintVal, Option<ExprId>, Span) {
    let mut tv = TaintVal::from_set(site.arg_taint, TaintSet::CLEAN);
    let mut expr = None;
    let mut span = default_span;
    for p in 0..64 {
        if (site.arg_param_mask >> p) & 1 != 0
            && let Some(&slot) = slots.get(p)
        {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    (tv, expr, span)
}

/// Returns `true` iff `expr` can refer to a sink function (either a built-in /
/// unresolved name or a resolved function/method/prelude definition, never a
/// shadowed non-alias local variable).
pub(super) fn expr_may_name_direct_sink(
    resolved: &zed_resolve::ResolvedUnit,
    expr: ExprId,
) -> bool {
    match resolved.expr_resolution(expr) {
        None | Some(zed_resolve::Resolution::Error) => true,
        Some(zed_resolve::Resolution::Single(def_id)) => resolved.def(*def_id).is_some_and(|d| {
            matches!(
                d.kind,
                zed_resolve::DefKind::Func
                    | zed_resolve::DefKind::Method { .. }
                    | zed_resolve::DefKind::Prelude { .. }
            )
        }),
        _ => false,
    }
}
