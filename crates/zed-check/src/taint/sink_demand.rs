//! Interprocedural clean-sink demands on callable parameters (`design/04-04 §6.1(3)`).
//!
//! A parameter whose value reaches a clean-only sink argument — directly, through a
//! callee parameter that itself carries such a demand, or from inside a capturing
//! closure — obliges every caller to pass `#clean`. Demands are accumulated as a
//! monotone `u64` parameter bitmask per callable ([`TaintSummary::param_sink_mask`])
//! during SCC summary solving, and tainted arguments are reported at each call site.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::lattice::{TaintLattice, TaintSet};
use super::sinks::{TaintSinkRule, TaintViolation, TaintViolationKind, make_sink_violation};
use super::transfer::TaintVal;
use super::{E_TAINT_PARAM_VIOLATION, TaintSummary};

impl TaintBuilder<'_> {
    /// Records that every parameter bit carried by `tv` reaches a clean-only sink,
    /// including outer parameters captured by an enclosing callable.
    pub(super) fn record_sink_demand(&mut self, tv: TaintVal) {
        self.cur_sink_pmask |= tv.param_mask;
        if let Some(owner) = tv.outer_owner
            && let Some(mask) = self.node_sink_pmask.get_mut(owner as usize)
            && (*mask | tv.outer_pmask) != *mask
        {
            *mask |= tv.outer_pmask;
            self.dirty_nodes.push(owner as usize);
        }
    }

    /// Records parameter demands for every clean-demanding slot of `rule` and, when
    /// `violations` is present, reports every tainted argument reaching such a slot.
    pub(super) fn check_sink_call(
        &mut self,
        rule: &TaintSinkRule,
        decl_nid: Option<usize>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
        let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
        let slots = map_sink_or_meta_slots(decl_meta, rule, self.interner, &labels, 0);
        for (pos, arg) in args.iter().enumerate() {
            let slot = slots[pos];
            let lbl = arg.label.and_then(|s| self.interner.resolve(s));
            if !rule.demands_clean_arg(slot, lbl) {
                continue;
            }
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
            self.record_and_report_sink(rule, slot, tv, span, violations.as_deref_mut());
        }
    }

    /// Checks a method-syntax sink invocation, distinguishing handle-receiver
    /// methods (`db.query(sql, params)`) from UFCS free-function sinks (`u.sqlQuery()`).
    #[expect(
        clippy::too_many_arguments,
        reason = "method sink check evaluates receiver and argument slots with span and violation tracking"
    )]
    pub(super) fn check_method_sink_call(
        &mut self,
        rule: &TaintSinkRule,
        decl_nid: Option<usize>,
        receiver: ExprId,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let ufcs_free = !rule.is_handle_receiver_method()
            || args.iter().all(|a| {
                a.label
                    .and_then(|s| self.interner.resolve(s))
                    .is_some_and(|l| !rule.clean_arg_labels.iter().any(|c| c == l))
            });
        if ufcs_free && rule.demands_clean_arg(0, None) {
            let recv_sp = self.ast.expr_span(receiver).unwrap_or_else(Span::synthetic);
            let (tv, span) = self.sink_slot_val(rule, Some(receiver), recv_val, recv_sp, expr_vals);
            self.record_and_report_sink(rule, 0, tv, span, violations.as_deref_mut());
        }
        let slot_offset = usize::from(ufcs_free);
        let labels: Vec<Option<SymId>> = args.iter().map(|a| a.label).collect();
        let decl_meta = decl_nid.and_then(|i| self.nodes.get(i));
        let slots = map_sink_or_meta_slots(decl_meta, rule, self.interner, &labels, slot_offset);
        for (pos, arg) in args.iter().enumerate() {
            let slot = slots[pos];
            let lbl = arg.label.and_then(|s| self.interner.resolve(s));
            if !rule.demands_clean_arg(slot, lbl) {
                continue;
            }
            let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            let (tv, span) = self.sink_slot_val(rule, arg.value, av, arg.span, expr_vals);
            self.record_and_report_sink(rule, slot, tv, span, violations.as_deref_mut());
        }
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
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mask = sum.param_sink_mask;
        if mask == 0 {
            return;
        }
        let report = !matches!(self.nodes[nid].key, TaintNodeKey::Lambda(_));
        let mut slots: Vec<(usize, TaintVal, Span)> = Vec::new();
        for (idx, &tv) in arg_vals.iter().enumerate().take(param_offset) {
            slots.push((idx, tv, recv_span));
        }
        let param_indices = map_call_arg_param_indices(&self.nodes[nid], args, param_offset);
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            if let Some(&tv) = arg_vals.get(pos + param_offset) {
                slots.push((pidx, tv, arg.span));
            }
        }
        for (pidx, tv, span) in slots {
            if pidx >= 64 || mask & (1u64 << pidx) == 0 {
                continue;
            }
            self.record_sink_demand(tv);
            let actual = tv.effective();
            if report
                && let Some(vs) = violations.as_deref_mut()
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
        for (pidx, &actual) in cb_arg_taints.iter().enumerate().take(64) {
            if mask & (1u64 << pidx) != 0 && !self.lattice.le(actual, TaintSet::CLEAN) {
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

pub(super) fn make_param_sink_violation(
    callee_name: &str,
    param_idx: usize,
    actual: TaintSet,
    arg_span: Span,
    param_span: Span,
    lattice: &TaintLattice,
) -> TaintViolation {
    let actual_str = lattice.format_set(actual);
    let diag = DiagDoc::error(
        E_TAINT_PARAM_VIOLATION,
        arg_span,
        format!(
            "call to `{callee_name}` parameter {param_idx} flows into a clean-only sink and expects `taint(#clean)`, but argument carries `taint({actual_str})`"
        ),
    )
    .with_secondary_label(param_span, "parameter reaches a clean-only sink inside this callee")
    .with_note("sanitize the argument through a `@sanitizer` function before passing it");
    TaintViolation {
        kind: TaintViolationKind::Param {
            callee_name: callee_name.to_owned(),
            param_idx,
        },
        actual,
        expected_max: TaintSet::CLEAN,
        span: arg_span,
        boundary_span: Some(param_span),
        diag,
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

/// Maps argument label sequence `labels` onto `meta`'s parameter slots matching
/// `crate::calls::assign_arg_slots` (named arguments first, then lowest unbound).
pub(super) fn map_labels_to_meta_indices(
    meta: &CallableMeta,
    labels: &[Option<SymId>],
    param_offset: usize,
) -> Vec<usize> {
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
        return map_labels_to_meta_indices(meta, labels, slot_offset);
    }
    map_sink_call_arg_slots(rule, interner, labels, slot_offset)
}

fn map_sink_call_arg_slots(
    rule: &TaintSinkRule,
    interner: &Interner,
    labels: &[Option<SymId>],
    slot_offset: usize,
) -> Vec<usize> {
    let mut claimed_clean: FastHashSet<usize> = FastHashSet::default();
    let mut seen_non_clean_label = false;
    for lbl_opt in labels {
        if let Some(lbl) = lbl_opt.and_then(|s| interner.resolve(s)) {
            if rule.clean_arg_labels.iter().any(|c| c == lbl)
                && let Some(&slot) = rule
                    .clean_arg_slots
                    .iter()
                    .find(|&&s| s >= slot_offset && !claimed_clean.contains(&s))
            {
                claimed_clean.insert(slot);
            } else {
                seen_non_clean_label = true;
            }
        }
    }
    let first_unclaimed_clean = rule
        .clean_arg_slots
        .iter()
        .copied()
        .find(|&s| s >= slot_offset && !claimed_clean.contains(&s));
    let mut out = Vec::with_capacity(labels.len());
    let mut next_pos = slot_offset;
    for (pos, lbl_opt) in labels.iter().enumerate() {
        if lbl_opt.is_some() {
            out.push(pos + slot_offset);
        } else {
            while claimed_clean.contains(&next_pos) {
                next_pos += 1;
            }
            if seen_non_clean_label
                && let Some(clean_slot) = first_unclaimed_clean
                && !rule.demands_clean_arg(next_pos, None)
            {
                out.push(clean_slot);
            } else {
                out.push(next_pos);
            }
            next_pos += 1;
        }
    }
    out
}

/// Maps receiver and explicit arguments onto `meta`'s parameter slots and
/// applies `sum` to compute the call's output [`TaintVal`] and per-slot taints.
pub(super) fn apply_single_callee_mapped(
    meta: &CallableMeta,
    sum: &TaintSummary,
    args: &[CallArg],
    arg_vals: &[TaintVal],
    param_offset: usize,
    all_in_secret: TaintSet,
) -> (TaintVal, Vec<TaintSet>) {
    let param_indices = map_call_arg_param_indices(meta, args, param_offset);
    let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
    let slot_count = meta.params.len().max(arg_vals.len()).max(max_idx);
    let mut mapped_taints = vec![TaintSet::CLEAN; slot_count];
    let mut mapped_pmasks = vec![0u64; slot_count];
    for idx in 0..param_offset.min(arg_vals.len()) {
        mapped_taints[idx] = mapped_taints[idx].join(arg_vals[idx].effective());
        mapped_pmasks[idx] |= arg_vals[idx].param_mask;
    }
    for (pos, &pidx) in param_indices.iter().enumerate() {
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
    let (res_outer_owner, res_outer_pmask) =
        collect_mapped_outer_pmask(sum, &param_indices, arg_vals, param_offset);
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

fn collect_mapped_outer_pmask(
    sum: &TaintSummary,
    param_indices: &[usize],
    arg_vals: &[TaintVal],
    param_offset: usize,
) -> (Option<u32>, u64) {
    let mut owner: Option<u32> = None;
    let mut pmask = 0u64;
    let mut merge = |pidx: usize, av: &TaintVal| {
        if sum.param_flows_to_return(pidx)
            && let Some(o) = av.outer_owner
        {
            if owner == Some(o) {
                pmask |= av.outer_pmask;
            } else if owner.is_none() {
                owner = Some(o);
                pmask = av.outer_pmask;
            }
        }
    };
    for (idx, av) in arg_vals.iter().enumerate().take(param_offset) {
        merge(idx, av);
    }
    for (pos, &pidx) in param_indices.iter().enumerate() {
        if let Some(av) = arg_vals.get(pos + param_offset) {
            merge(pidx, av);
        }
    }
    (owner, pmask)
}
