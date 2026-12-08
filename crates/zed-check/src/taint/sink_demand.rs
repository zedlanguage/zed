//! Interprocedural clean-sink demands on callable parameters (`design/04-04 §6.1(3)`).
//!
//! A parameter whose value reaches a clean-only sink argument — directly, through a
//! callee parameter that itself carries such a demand, or from inside a capturing
//! closure — obliges every caller to pass `#clean`. Demands are accumulated as a
//! monotone `u64` parameter bitmask per callable ([`TaintSummary::param_sink_mask`])
//! during SCC summary solving, and tainted arguments are reported at each call site.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::hof_carry::param_bit;
use super::lattice::TaintSet;
use super::param_flow::{make_param_sink_violation, map_sink_call_arg_slots};
use super::sinks::{TaintSinkRule, TaintViolation, make_sink_violation};
use super::transfer::TaintVal;

impl TaintBuilder<'_> {
    /// Records that every parameter bit carried by `tv` reaches a clean-only sink,
    /// including all outer parameters captured across nested callables (failing closed
    /// across all ancestors when outer capture slots saturate).
    pub(super) fn record_sink_demand(&mut self, tv: TaintVal) {
        self.cur_sink_pmask |= tv.param_mask;
        for (owner, pm) in tv.outer.slots.into_iter().flatten() {
            if let Some(mask) = self.node_sink_pmask.get_mut(owner as usize)
                && (*mask | pm) != *mask
            {
                *mask |= pm;
                self.dirty_nodes.push(owner as usize);
            }
        }
        if tv.outer.saturated {
            self.saturate_ancestor_sink_masks();
        }
    }

    /// Records parameter demands for every clean-demanding slot of `rule` and, when
    /// `violations` is present, reports every tainted argument reaching such a slot
    /// (including omitted declared parameter defaults, `O-B6`).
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
        call_span: Span,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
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
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            if slot + skip < supplied_vals.len() {
                supplied_vals[slot + skip] = Some(av);
            }
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            if !sink_slot_demands_clean(rule, decl_meta, self.interner, slot, arg.label, 0) {
                continue;
            }
            let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
            self.record_and_report_sink(rule, slot, tv, span, violations.as_deref_mut());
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
        recv_val: TaintVal,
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
            self.record_and_report_sink(rule, 0, tv, span, violations.as_deref_mut());
        }
        let slot_offset = usize::from(ufcs_free);
        let skip = usize::from(slot_offset != 0 || is_decl_method);
        let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
        let mut supplied_vals = vec![None; decl_meta.map_or(0, |m| m.params.len())];
        if !supplied_vals.is_empty() && (is_decl_method || ufcs_free) {
            supplied_vals[0] = Some(recv_val);
        }
        let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
        let slots = map_sink_or_meta_slots(decl_meta, rule, self.interner, &labels, slot_offset);
        for (pos, arg) in args.iter().enumerate() {
            let slot = slots[pos];
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            let pidx = slot + usize::from(slot_offset == 0 && is_decl_method);
            if pidx < supplied_vals.len() {
                supplied_vals[pidx] = Some(av);
            }
            let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
            if sink_slot_demands_clean(rule, decl_meta, self.interner, slot, arg.label, slot_offset)
            {
                let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
                self.record_and_report_sink(rule, slot, tv, span, violations.as_deref_mut());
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
        fallback: TaintVal,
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
            (fallback, default_span)
        }
    }

    pub(super) fn record_and_report_sink(
        &mut self,
        rule: &TaintSinkRule,
        slot: usize,
        tv: TaintVal,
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

    /// Propagates the parameter sink demands of callee `nid` onto the caller's own
    /// parameters and reports tainted arguments bound to demanding parameter slots.
    /// Lambda callees are reported inside their bodies through seeded parameter taint.
    #[expect(
        clippy::too_many_arguments,
        reason = "maps receiver and labeled/positional arguments onto demanding callee slots"
    )]
    pub(super) fn apply_callee_sink_demands(
        &mut self,
        nid: usize,
        sum: &TaintSummary,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        call_span: Span,
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mask = sum.param_sink_mask;
        let has_default_demands = self.nodes[nid].params.iter().any(|p| {
            p.default_nid
                .is_some_and(|d| summaries[d as usize].param_sink_mask != 0)
        });
        if mask == 0 && !has_default_demands {
            return;
        }
        let report = !matches!(self.nodes[nid].key, TaintNodeKey::Lambda(_));
        let pcount = self.nodes[nid].params.len();
        let mut supplied = vec![false; pcount];
        let mut slot_vals = vec![TaintVal::CLEAN; pcount];
        let mut slot_spans = vec![call_span; pcount];
        let mut extra_slots: Vec<(usize, TaintVal, Span)> = Vec::new();
        for (idx, &tv) in arg_vals.iter().enumerate().take(param_offset) {
            if idx < pcount {
                supplied[idx] = true;
                slot_vals[idx] = slot_vals[idx].join(tv);
                slot_spans[idx] = recv_span;
            } else {
                extra_slots.push((idx, tv, recv_span));
            }
        }
        let param_indices = map_call_arg_param_indices(&self.nodes[nid], args, param_offset);
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            if let Some(&tv) = arg_vals.get(pos + param_offset) {
                if pidx < pcount {
                    supplied[pidx] = true;
                    slot_vals[pidx] = slot_vals[pidx].join(tv);
                    slot_spans[pidx] = arg.span;
                } else {
                    extra_slots.push((pidx, tv, arg.span));
                }
            }
        }
        let mut combined_mask = mask;
        for pidx in 0..pcount {
            if !supplied[pidx]
                && let Some(dnid) = self.nodes[nid].params[pidx].default_nid
            {
                let dtv =
                    self.eval_omitted_param_default(dnid as usize, summaries, &slot_vals[..pidx]);
                slot_vals[pidx] = dtv;
                combined_mask |= summaries[dnid as usize].param_sink_mask;
            }
        }
        let all_slots = (0..pcount)
            .map(|i| (i, slot_vals[i], slot_spans[i]))
            .chain(extra_slots);
        for (pidx, tv, span) in all_slots {
            if combined_mask & param_bit(pidx) != 0 {
                self.report_callee_param_sink_slot(
                    nid,
                    pidx,
                    tv,
                    span,
                    report,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    fn report_callee_param_sink_slot(
        &mut self,
        nid: usize,
        pidx: usize,
        tv: TaintVal,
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

    /// Applies parameter sink demands of a named higher-order callback `nid`: every
    /// receiver/extra parameter bit conservatively inherits the demand, and tainted
    /// callback argument slots bound to demanding parameters are reported.
    pub(super) fn apply_hof_callback_sink_demands(
        &mut self,
        nid: usize,
        sum: &TaintSummary,
        flow_vals: [TaintVal; 2],
        cb_arg_taints: &[TaintSet],
        arg_span: Span,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mask = sum.param_sink_mask;
        if mask == 0 {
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
            if mask & param_bit(pidx) != 0 && !self.lattice.le(actual, TaintSet::CLEAN) {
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

/// Maps each explicit `CallArg` (`args[pos]`) to its canonical callee parameter
/// index (`>= param_offset`), binding named arguments first and filling
/// remaining unbound parameter slots left-to-right with unlabeled arguments.
pub(super) fn map_call_arg_param_indices(
    meta: &CallableMeta,
    args: &[CallArg],
    param_offset: usize,
) -> Vec<usize> {
    let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
    map_labels_to_meta_indices(meta, &labels, param_offset)
}

/// Maps argument label sequence `labels` onto `meta`'s parameter slots:
/// strictly positional for lambdas (`R6-R7-U6`, matching runtime and
/// typechecker semantics), and named-before-positional (`assign_arg_slots`)
/// for named functions/methods.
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
            && let Some(idx) = meta
                .params
                .iter()
                .enumerate()
                .skip(param_offset)
                .find_map(|(i, p)| (p.name == *lbl).then_some(i))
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

pub(super) fn is_method_meta(meta: &CallableMeta) -> bool {
    meta.params
        .first()
        .is_some_and(|p| p.name == SymId(u32::MAX))
}

/// Returns `true` iff argument at canonical `slot` (with optional AST label)
/// demands `#clean`. When a sink's declared `meta` is known and `label_sym`
/// matches an explicit parameter of `meta`, canonical slot membership decides
/// without fail-closing known non-clean parameters (`R6-R5-U5`).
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
        && meta.params.iter().skip(slot_offset).any(|p| p.name == lsym)
    {
        return rule.clean_arg_slots.contains(&slot)
            || lbl.is_some_and(|l| rule.clean_arg_labels.iter().any(|c| c == l));
    }
    rule.demands_clean_arg(slot, lbl)
}

/// Maps sink-call argument labels to canonical slots using the sink's declared
/// parameter list when present (`assign_arg_slots`), falling back to a fail-closed
/// mapping for undeclared built-in/custom sinks.
pub(super) fn map_sink_or_meta_slots(
    decl_meta: Option<&CallableMeta>,
    rule: &TaintSinkRule,
    interner: &Interner,
    labels: &[Option<SymId>],
    slot_offset: usize,
) -> Vec<usize> {
    if let Some(meta) = decl_meta {
        if slot_offset == 0 && is_method_meta(meta) {
            return map_labels_to_meta_indices(meta, labels, 1)
                .into_iter()
                .map(|i| i.saturating_sub(1))
                .collect();
        }
        return map_labels_to_meta_indices(meta, labels, slot_offset);
    }
    map_sink_call_arg_slots(rule, interner, labels, slot_offset)
}
