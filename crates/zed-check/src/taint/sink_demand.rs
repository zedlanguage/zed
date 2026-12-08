//! Interprocedural clean-sink demands on callable parameters (`design/04-04 §6.1(3)`).
//!
//! Uses exact growable [`ParamMask`] bitsets with `O(popcount)` bit iteration
//! and `O(1)` parameter-name slot lookup (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
pub(super) use super::closure_env_ret::{is_method_meta, map_sink_or_meta_slots};
use super::lattice::TaintSet;
use super::param_flow::make_param_sink_violation;
use super::param_mask::ParamMask;
use super::sinks::{TaintSinkRule, TaintViolation, make_sink_violation};
use super::transfer::TaintVal;

type CalleeSinkSlots = (
    Vec<TaintVal>,
    Vec<Span>,
    Vec<(usize, TaintVal, Span)>,
    ParamMask,
);

impl TaintBuilder<'_> {
    /// Records parameter demands for every clean-demanding slot of `rule` and,
    /// when `violations` is present, reports every tainted argument reaching
    /// such a slot (including omitted declared parameter defaults, `O-B6`).
    #[expect(
        clippy::too_many_arguments,
        reason = "sink call check inspects explicit args and omitted parameter defaults with span and summaries"
    )]
    pub(super) fn check_sink_call(
        &mut self,
        rule: &TaintSinkRule,
        decl_nid: Option<usize>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        positional: bool,
        call_span: Span,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let labels: Vec<Option<SymId>> = if positional {
            vec![None; args.len()]
        } else {
            args.iter().map(|a| a.label).collect()
        };
        let decl_meta_is_method = decl_nid
            .and_then(|i| self.nodes.get(i))
            .is_some_and(is_method_meta);
        let skip = usize::from(decl_meta_is_method);
        let param_len = decl_nid
            .and_then(|i| self.nodes.get(i))
            .map_or(0, |m| m.params.len());
        let mut supplied_vals: Vec<Option<TaintVal>> = vec![None; param_len];
        let slots = map_sink_or_meta_slots(
            decl_nid.and_then(|i| self.nodes.get(i)),
            rule,
            self.interner,
            &labels,
            0,
        );
        for (pos, arg) in args.iter().enumerate() {
            let slot = slots[pos];
            let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
            if slot + skip < supplied_vals.len() {
                supplied_vals[slot + skip] = Some(av.clone());
            }
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            let eff_label = (!positional).then_some(arg.label).flatten();
            if sink_slot_demands_clean(rule, decl_meta, self.interner, slot, eff_label, 0) {
                let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
                self.record_and_report_sink(rule, slot, &tv, span, violations.as_deref_mut());
            }
        }
        self.check_omitted_sink_defaults(
            rule,
            decl_nid,
            &supplied_vals,
            skip,
            0,
            call_span,
            summaries,
            violations,
        );
    }

    /// Checks a method-syntax sink invocation, distinguishing handle-receiver
    /// methods (`db.query(sql, params)`) and custom `Decl::Method` sinks (`C-B4`)
    /// from UFCS free-function sinks (`u.sqlQuery()`).
    #[expect(
        clippy::too_many_arguments,
        reason = "method sink check evaluates receiver, explicit args, and omitted defaults with summaries"
    )]
    pub(super) fn check_method_sink_call(
        &mut self,
        rule: &TaintSinkRule,
        decl_nid: Option<usize>,
        receiver: ExprId,
        recv_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        call_span: Span,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let is_decl_method = decl_nid
            .and_then(|i| self.nodes.get(i))
            .is_some_and(is_method_meta);
        let ufcs_free = self.is_ufcs_free_method_sink(rule, is_decl_method, args);
        if ufcs_free && rule.demands_clean_arg(0, None) {
            let recv_sp = self.ast.expr_span(receiver).unwrap_or_else(Span::synthetic);
            let (tv, span) = self.sink_slot_val(rule, Some(receiver), recv_val, recv_sp, expr_vals);
            self.record_and_report_sink(rule, 0, &tv, span, violations.as_deref_mut());
        }
        let slot_offset = usize::from(ufcs_free);
        let skip = usize::from(slot_offset != 0 || is_decl_method);
        let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
        let mut supplied_vals = vec![None; decl_meta.map_or(0, |m| m.params.len())];
        if !supplied_vals.is_empty() && (is_decl_method || ufcs_free) {
            supplied_vals[0] = Some(recv_val.clone());
        }
        let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
        let slots = map_sink_or_meta_slots(decl_meta, rule, self.interner, &labels, slot_offset);
        for (pos, arg) in args.iter().enumerate() {
            let slot = slots[pos];
            let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
            let pidx = slot + usize::from(slot_offset == 0 && is_decl_method);
            if pidx < supplied_vals.len() {
                supplied_vals[pidx] = Some(av.clone());
            }
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            if sink_slot_demands_clean(rule, decl_meta, self.interner, slot, arg.label, slot_offset)
            {
                let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
                self.record_and_report_sink(rule, slot, &tv, span, violations.as_deref_mut());
            }
        }
        self.check_omitted_sink_defaults(
            rule,
            decl_nid,
            &supplied_vals,
            skip,
            slot_offset,
            call_span,
            summaries,
            violations,
        );
    }

    fn is_ufcs_free_method_sink(
        &self,
        rule: &TaintSinkRule,
        is_decl_method: bool,
        args: &[CallArg],
    ) -> bool {
        !is_decl_method
            && (!rule.is_handle_receiver_method()
                || args.iter().all(|a| {
                    a.label
                        .and_then(|s| self.interner.resolve(s))
                        .is_some_and(|l| !rule.clean_arg_labels.iter().any(|c| c == l))
                }))
    }

    pub(super) fn sink_slot_val(
        &self,
        rule: &TaintSinkRule,
        val_expr: Option<ExprId>,
        fallback: &TaintVal,
        default_span: Span,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (TaintVal, Span) {
        if rule.check_first_array_elem
            && let Some(val_eid) = val_expr
            && let Some(Expr::Array(elems)) = self.ast.expr(val_eid)
        {
            match elems.first() {
                Some(&first) => (
                    self.live_val(first, expr_vals),
                    self.ast.expr_span(first).unwrap_or(default_span),
                ),
                None => (TaintVal::CLEAN, default_span),
            }
        } else {
            (fallback.clone(), default_span)
        }
    }

    pub(super) fn record_and_report_sink(
        &mut self,
        rule: &TaintSinkRule,
        slot: usize,
        tv: &TaintVal,
        span: Span,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        self.record_sink_demand(tv);
        let actual = tv.effective();
        if let Some(vs) = violations
            && !self.lattice.le(actual, TaintSet::CLEAN)
        {
            vs.push(make_sink_violation(rule, slot, actual, span, &self.lattice));
        }
    }

    /// Propagates the parameter sink demands of callee `nid` onto the caller's
    /// parameters and reports tainted arguments bound to demanding slots in
    /// `O(|params| + popcount)`.
    #[expect(
        clippy::too_many_arguments,
        reason = "maps receiver and labeled/positional arguments onto demanding callee slots"
    )]
    pub(super) fn apply_callee_sink_demands(
        &mut self,
        nid: usize,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        call_span: Span,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mask = self.node_sink_pmask[nid].clone();
        let has_default_demands = self.nodes[nid].params.iter().any(|p| {
            p.default_nid
                .is_some_and(|d| !self.node_sink_pmask[d as usize].is_empty())
        });
        if mask.is_empty() && !has_default_demands {
            return;
        }
        let report = !matches!(self.nodes[nid].key, TaintNodeKey::Lambda(_));
        let (slot_vals, slot_spans, extra_slots, combined_mask) = self.collect_callee_sink_slots(
            nid,
            mask,
            args,
            arg_vals,
            param_offset,
            positional,
            recv_span,
            call_span,
            summaries,
        );
        let pcount = slot_vals.len();
        let mut demanding = Vec::new();
        combined_mask.for_each_bit(|pidx| {
            if pidx < pcount {
                demanding.push(pidx);
            }
        });
        for pidx in demanding {
            self.report_callee_param_sink_slot(
                nid,
                pidx,
                &slot_vals[pidx],
                slot_spans[pidx],
                report,
                violations.as_deref_mut(),
            );
        }
        for (pidx, tv, span) in extra_slots {
            if combined_mask.contains(pidx) {
                self.report_callee_param_sink_slot(
                    nid,
                    pidx,
                    &tv,
                    span,
                    report,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "collects mapped receiver, argument, and omitted default values with combined sink mask"
    )]
    fn collect_callee_sink_slots(
        &self,
        nid: usize,
        mut combined_mask: ParamMask,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        call_span: Span,
        summaries: &[TaintSummary],
    ) -> CalleeSinkSlots {
        let pcount = self.nodes[nid].params.len();
        let mut supplied = vec![false; pcount];
        let mut slot_vals = vec![TaintVal::CLEAN; pcount];
        let mut slot_spans = vec![call_span; pcount];
        let mut extra_slots = Vec::new();
        for (idx, tv) in arg_vals.iter().enumerate().take(param_offset) {
            if idx < pcount {
                supplied[idx] = true;
                slot_vals[idx].join_in_place(tv);
                slot_spans[idx] = recv_span;
            } else {
                extra_slots.push((idx, tv.clone(), recv_span));
            }
        }
        let param_indices =
            map_call_arg_param_indices_mode(&self.nodes[nid], args, param_offset, positional);
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            if let Some(tv) = arg_vals.get(pos + param_offset) {
                if pidx < pcount {
                    supplied[pidx] = true;
                    slot_vals[pidx].join_in_place(tv);
                    slot_spans[pidx] = arg.span;
                } else {
                    extra_slots.push((pidx, tv.clone(), arg.span));
                }
            }
        }
        for pidx in 0..pcount {
            if !supplied[pidx]
                && let Some(dnid) = self.nodes[nid].params[pidx].default_nid
            {
                slot_vals[pidx] =
                    self.eval_omitted_param_default(dnid as usize, summaries, &slot_vals[..pidx]);
                combined_mask.union_assign(&self.node_sink_pmask[dnid as usize]);
            }
        }
        (slot_vals, slot_spans, extra_slots, combined_mask)
    }

    fn report_callee_param_sink_slot(
        &mut self,
        nid: usize,
        pidx: usize,
        tv: &TaintVal,
        span: Span,
        report: bool,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        self.record_sink_demand(tv);
        let actual = tv.effective();
        if report
            && let Some(vs) = violations
            && !self.lattice.le(actual, TaintSet::CLEAN)
        {
            let meta = &self.nodes[nid];
            let param_span = meta.params.get(pidx).map_or(meta.span, |p| p.span);
            vs.push(make_param_sink_violation(
                &meta.name,
                pidx,
                actual,
                span,
                param_span,
                &self.lattice,
            ));
        }
    }

    /// Applies parameter sink demands of a named higher-order callback `nid`.
    pub(super) fn apply_hof_callback_sink_demands(
        &mut self,
        nid: usize,
        flow_vals: [&TaintVal; 2],
        cb_arg_taints: &[TaintSet],
        arg_span: Span,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mask = self.node_sink_pmask[nid].clone();
        if mask.is_empty() {
            return;
        }
        for tv in flow_vals {
            self.record_sink_demand(tv);
        }
        let Some(vs) = violations else {
            return;
        };
        if matches!(self.nodes[nid].key, TaintNodeKey::Lambda(_)) {
            return;
        }
        let meta = &self.nodes[nid];
        for (pidx, &actual) in cb_arg_taints.iter().enumerate() {
            if mask.contains(pidx) && !self.lattice.le(actual, TaintSet::CLEAN) {
                let param_span = meta.params.get(pidx).map_or(meta.span, |p| p.span);
                vs.push(make_param_sink_violation(
                    &meta.name,
                    pidx,
                    actual,
                    arg_span,
                    param_span,
                    &self.lattice,
                ));
            }
        }
    }
}

pub(super) fn map_call_arg_param_indices(
    meta: &CallableMeta,
    args: &[CallArg],
    param_offset: usize,
) -> Vec<usize> {
    map_call_arg_param_indices_mode(meta, args, param_offset, false)
}

pub(super) fn map_call_arg_param_indices_mode(
    meta: &CallableMeta,
    args: &[CallArg],
    param_offset: usize,
    positional: bool,
) -> Vec<usize> {
    if positional || matches!(meta.key, TaintNodeKey::Lambda(_)) {
        return (0..args.len()).map(|pos| param_offset + pos).collect();
    }
    let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    map_labels_to_meta_indices(meta, &labels, param_offset)
}

/// Maps argument label sequence `labels` onto `meta`'s parameter slots in
/// `O(|labels|)` via `meta.param_name_to_idx` (`R6-R9-U4`): strictly positional
/// for lambdas, and named-before-positional for named functions/methods.
pub(super) fn map_labels_to_meta_indices(
    meta: &CallableMeta,
    labels: &[Option<SymId>],
    param_offset: usize,
) -> Vec<usize> {
    if matches!(meta.key, TaintNodeKey::Lambda(_)) {
        return (0..labels.len()).map(|pos| param_offset + pos).collect();
    }
    let slot_cap = meta.params.len().max(labels.len() + param_offset);
    let mut assigned = vec![false; slot_cap];
    for slot in assigned.iter_mut().take(param_offset.min(slot_cap)) {
        *slot = true;
    }
    let mut out = vec![usize::MAX; labels.len()];
    for (pos, lbl_opt) in labels.iter().enumerate() {
        if let Some(lbl) = lbl_opt
            && let Some(&idx) = meta.param_name_to_idx.get(lbl)
            && idx >= param_offset
        {
            out[pos] = idx;
            if idx < assigned.len() {
                assigned[idx] = true;
            }
        }
    }
    let mut next_free = param_offset;
    for slot in &mut out {
        if *slot != usize::MAX {
            continue;
        }
        while next_free < assigned.len() && assigned[next_free] {
            next_free += 1;
        }
        *slot = next_free;
        if next_free < assigned.len() {
            assigned[next_free] = true;
        }
        next_free += 1;
    }
    out
}

/// Returns `true` iff argument at canonical `slot` (with optional AST label)
/// demands `#clean`.
pub(super) fn sink_slot_demands_clean(
    rule: &TaintSinkRule,
    decl_meta: Option<&CallableMeta>,
    interner: &Interner,
    slot: usize,
    label_sym: Option<SymId>,
    slot_offset: usize,
) -> bool {
    let lbl = label_sym.and_then(|s| interner.resolve(s));
    if let (Some(meta), Some(lsym)) = (decl_meta, label_sym)
        && meta
            .param_name_to_idx
            .get(&lsym)
            .is_some_and(|&idx| idx >= slot_offset)
    {
        return rule.clean_arg_slots.contains(&slot)
            || lbl.is_some_and(|l| rule.clean_arg_labels.iter().any(|c| c == l));
    }
    rule.demands_clean_arg(slot, lbl)
}
