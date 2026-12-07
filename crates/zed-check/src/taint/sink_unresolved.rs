//! Unresolved/external higher-order sink/wrapper dispatch, canonical
//! receiver/argument slot mapping (including punned arguments and omitted
//! defaults), and direct sink-callee guards (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Stmt};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::sink_demand::map_call_arg_param_indices;
use super::sink_flow::{merge_strings, merge_u32s, push_unique_str, push_unique_u32};
use super::sink_nested::ExprFlowVal;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

#[derive(Clone, Copy)]
pub(super) struct MappedArgSlot {
    pub(super) expr: Option<ExprId>,
    pub(super) pun_def: Option<DefId>,
    pub(super) val: TaintVal,
    pub(super) span: Span,
}

impl TaintBuilder<'_> {
    /// Fail-closed default when an unresolved/external HOF receives a sink,
    /// clean-param wrapper, or lambda alongside tainted arguments.
    #[expect(
        clippy::too_many_arguments,
        reason = "unresolved HOF check inspects receiver and explicit/punned operands against sinks and wrappers"
    )]
    pub(super) fn check_unresolved_hof_sink_args(
        &mut self,
        call_eid: ExprId,
        receiver: Option<(ExprId, TaintVal)>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let operands = self.collect_unresolved_operands(call_eid, receiver, args, arg_vals);
        for (i, &op) in operands.iter().enumerate() {
            let mut sink_names = Vec::new();
            self.collect_slot_sinks(op, &mut sink_names);
            for sink_name in &sink_names {
                self.check_unresolved_hof_sink(
                    sink_name,
                    i,
                    &operands,
                    expr_vals,
                    violations.as_deref_mut(),
                );
            }
            let mut fn_nodes = Vec::new();
            self.collect_slot_fn_targets(op, &mut fn_nodes);
            for target_nid in fn_nodes {
                if sink_names
                    .iter()
                    .any(|s| s == &self.nodes[target_nid as usize].name)
                {
                    continue;
                }
                self.check_unresolved_hof_fn_target(
                    target_nid as usize,
                    i,
                    &operands,
                    summaries,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    fn collect_unresolved_operands(
        &self,
        call_eid: ExprId,
        receiver: Option<(ExprId, TaintVal)>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) -> Vec<MappedArgSlot> {
        let mut operands = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some((recv_expr, recv_val)) = receiver {
            let sp = self
                .ast
                .expr_span(recv_expr)
                .unwrap_or_else(Span::synthetic);
            operands.push(MappedArgSlot {
                expr: Some(recv_expr),
                pun_def: None,
                val: recv_val,
                span: sp,
            });
        }
        for (i, arg) in args.iter().enumerate() {
            let av = arg_vals.get(i).copied().unwrap_or(TaintVal::CLEAN);
            let pun_def = resolve_pun_def(self.resolved, call_eid, i, arg);
            operands.push(MappedArgSlot {
                expr: arg.value,
                pun_def,
                val: av,
                span: arg.span,
            });
        }
        operands
    }

    fn check_unresolved_hof_sink(
        &mut self,
        sink_name: &str,
        sink_idx: usize,
        operands: &[MappedArgSlot],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(rule) = self.config.find_sink(sink_name, false).cloned() else {
            return;
        };
        if !rule.demands_clean_arg(0, None) {
            return;
        }
        for (j, &other) in operands.iter().enumerate() {
            if j == sink_idx {
                continue;
            }
            let (tv, sp) = self.sink_slot_val(&rule, other.expr, other.val, other.span, expr_vals);
            self.record_and_report_sink(&rule, 0, tv, sp, violations.as_deref_mut());
        }
    }

    fn check_unresolved_hof_fn_target(
        &mut self,
        tid: usize,
        fn_idx: usize,
        operands: &[MappedArgSlot],
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let sum = summaries[tid];
        let lam_eid = match self.nodes[tid].key {
            TaintNodeKey::Lambda(e) => Some(e),
            _ => None,
        };
        let pcount = self.nodes[tid].params.len();
        for (j, &other) in operands.iter().enumerate() {
            if j == fn_idx {
                continue;
            }
            for pidx in 0..pcount {
                if let Some(le) = lam_eid {
                    self.record_lambda_param_taint(le, pidx, other.val.effective());
                }
                self.check_target_param_slot(
                    tid,
                    &sum,
                    lam_eid.is_some(),
                    pidx,
                    other.val,
                    other.span,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    pub(super) fn collect_slot_sinks(&self, slot: MappedArgSlot, out: &mut Vec<String>) {
        if let Some(e) = slot.expr {
            self.collect_expr_sinks(e, false, out);
        } else if let Some(d) = slot.pun_def {
            self.collect_def_sinks(d, out);
        }
    }

    pub(super) fn collect_slot_fn_targets(&self, slot: MappedArgSlot, out: &mut Vec<u32>) {
        if let Some(e) = slot.expr {
            self.resolve_call_nodes(e, Some(e), out);
            self.collect_expr_fn_targets(e, out);
        } else if let Some(d) = slot.pun_def {
            self.collect_def_fn_targets(d, out);
        }
    }

    /// Collects every sink name that `root` may evaluate to (direct name, alias,
    /// nested struct/record/`with`/pattern, lambda/method/curried return).
    pub(super) fn collect_expr_sinks(&self, root: ExprId, _is_method: bool, out: &mut Vec<String>) {
        let flow = self.eval_expr_flow(root);
        merge_strings(out, &flow.sinks);
    }

    /// Collects every callable node ID (`Def` or `Lambda`) that `root` may evaluate to.
    pub(super) fn collect_expr_fn_targets(&self, root: ExprId, out: &mut Vec<u32>) {
        let flow = self.eval_expr_flow(root);
        merge_u32s(out, &flow.fns);
    }

    pub(super) fn collect_def_sinks(&self, def_id: DefId, out: &mut Vec<String>) {
        if let Some(aliases) = self.flows.local_sink_aliases.get(&def_id) {
            merge_strings(out, aliases);
        }
        if let Some(info) = self.resolved.def(def_id)
            && matches!(
                info.kind,
                zed_resolve::DefKind::Func
                    | zed_resolve::DefKind::Method { .. }
                    | zed_resolve::DefKind::Prelude { .. }
            )
            && let Some(name) = self.interner.resolve(info.name)
            && self.config.find_sink(name, false).is_some()
        {
            push_unique_str(out, name);
        }
    }

    pub(super) fn collect_def_fn_targets(&self, def_id: DefId, out: &mut Vec<u32>) {
        if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(def_id))
            && !self.nodes[nid as usize].is_value_bind
        {
            push_unique_u32(out, nid);
        }
        if let Some(aliases) = self.local_fn_aliases.get(&def_id) {
            merge_u32s(out, aliases);
        }
    }

    pub(super) fn push_flow_children(&self, expr: &Expr, stack: &mut Vec<ExprId>) {
        match expr {
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(*then_branch);
                if let Some(el) = else_branch {
                    stack.push(*el);
                }
            }
            Expr::Match { arms, .. } => stack.extend(arms.iter().map(|a| a.body)),
            Expr::Else { expr: inner, arms } => {
                stack.push(*inner);
                stack.extend(arms.iter().map(|a| a.body));
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Return(es)) = self.ast.stmt(sid) {
                        stack.extend(es.iter().copied());
                    }
                }
            }
            Expr::Annotated { expr: inner, .. }
            | Expr::WithFacet { base: inner, .. }
            | Expr::Index {
                receiver: inner, ..
            } => stack.push(*inner),
            Expr::Array(items) | Expr::Tuple(items) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }

    /// Maps receiver, explicit/punned arguments, and omitted parameter defaults
    /// onto canonical callee parameter indices (`0..slot_count`).
    #[expect(
        clippy::too_many_arguments,
        reason = "slot builder maps receiver, explicit/punned call args, and omitted defaults onto callee slots"
    )]
    pub(super) fn build_mapped_slots(
        &self,
        callee_nid: usize,
        call_eid: ExprId,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        summaries: &[TaintSummary],
    ) -> Vec<MappedArgSlot> {
        let meta = &self.nodes[callee_nid];
        let call_span = self.ast.expr_span(call_eid).unwrap_or(recv_span);
        let param_indices = map_call_arg_param_indices(meta, args, param_offset);
        let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
        let slot_count = meta.params.len().max(arg_vals.len()).max(max_idx);
        let mut supplied = vec![false; slot_count];
        let mut slots = vec![
            MappedArgSlot {
                expr: None,
                pun_def: None,
                val: TaintVal::CLEAN,
                span: call_span,
            };
            slot_count
        ];
        for idx in 0..param_offset.min(arg_vals.len()) {
            supplied[idx] = true;
            slots[idx] = MappedArgSlot {
                expr: if idx == 0 { receiver_expr } else { None },
                pun_def: None,
                val: arg_vals[idx],
                span: recv_span,
            };
        }
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            if pidx < slot_count
                && let Some(&av) = arg_vals.get(pos + param_offset)
            {
                supplied[pidx] = true;
                slots[pidx] = MappedArgSlot {
                    expr: arg.value,
                    pun_def: resolve_pun_def(self.resolved, call_eid, pos, arg),
                    val: av,
                    span: arg.span,
                };
            }
        }
        for (pidx, p) in meta.params.iter().enumerate() {
            if pidx < slot_count
                && !supplied[pidx]
                && let Some(dnid) = p.default_nid
            {
                slots[pidx] = MappedArgSlot {
                    expr: p.default_expr,
                    pun_def: None,
                    val: self.default_node_val(dnid as usize, summaries),
                    span: call_span,
                };
            }
        }
        slots
    }
}

pub(super) fn resolve_pun_def(
    resolved: &zed_resolve::ResolvedUnit,
    call_eid: ExprId,
    pos: usize,
    arg: &CallArg,
) -> Option<DefId> {
    if arg.value.is_some() {
        return None;
    }
    match resolved.call_arg_pun_resolution(call_eid, pos) {
        Some(Resolution::Single(d)) => Some(*d),
        _ => None,
    }
}

/// Returns `true` iff `expr` can refer to a sink function (either a built-in /
/// unresolved name or a resolved function/method/prelude definition, never a
/// shadowed non-alias local variable).
pub(super) fn expr_may_name_direct_sink(
    resolved: &zed_resolve::ResolvedUnit,
    expr: ExprId,
) -> bool {
    match resolved.expr_resolution(expr) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(def_id)) => resolved.def(*def_id).is_some_and(|d| {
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

pub(super) fn project_flow_field(
    rv: ExprFlowVal,
    field: SymId,
    allow_fallback: bool,
) -> ExprFlowVal {
    let had_fields = !rv.field_sinks.is_empty() || !rv.field_fns.is_empty();
    let mut out = project_flow_by_path(&rv, &[field]);
    if !had_fields && allow_fallback {
        out.sinks = rv.sinks;
        out.fns = rv.fns;
    }
    out
}

pub(super) fn finish_flow_with(paths: &[Vec<SymId>], vals: &mut Vec<ExprFlowVal>) -> ExprFlowVal {
    let total = 1 + paths.len();
    let start = vals.len().saturating_sub(total);
    let mut drained = vals.drain(start..);
    let base = drained.next().unwrap_or_default();
    let mut out = ExprFlowVal {
        sinks: Vec::new(),
        fns: Vec::new(),
        field_sinks: base
            .field_sinks
            .into_iter()
            .filter(|(p, _)| !paths.iter().any(|up| !up.is_empty() && p.starts_with(up)))
            .collect(),
        field_fns: base
            .field_fns
            .into_iter()
            .filter(|(p, _)| !paths.iter().any(|up| !up.is_empty() && p.starts_with(up)))
            .collect(),
    };
    for (upath, uval) in paths.iter().zip(drained) {
        out.attach_under_path(upath, &uval);
    }
    out
}

pub(super) fn project_flow_by_path(flow: &ExprFlowVal, path: &[SymId]) -> ExprFlowVal {
    if path.is_empty() {
        return ExprFlowVal {
            sinks: flow.sinks.clone(),
            fns: flow.fns.clone(),
            field_sinks: flow.field_sinks.clone(),
            field_fns: flow.field_fns.clone(),
        };
    }
    let mut out = ExprFlowVal::default();
    project_entries_by_path(
        &flow.field_sinks,
        path,
        &mut out.sinks,
        &mut out.field_sinks,
    );
    project_entries_by_path(&flow.field_fns, path, &mut out.fns, &mut out.field_fns);
    out
}

fn project_entries_by_path<T: PartialEq + Clone>(
    src: &[(Vec<SymId>, Vec<T>)],
    path: &[SymId],
    direct_out: &mut Vec<T>,
    sub_out: &mut Vec<(Vec<SymId>, Vec<T>)>,
) {
    for (p, vals) in src {
        if p.as_slice() == path {
            merge_unique(direct_out, vals);
        } else if p.starts_with(path) {
            merge_path_one(sub_out, &p[path.len()..], vals);
        }
    }
}

pub(super) fn merge_unique<T: PartialEq + Clone>(dst: &mut Vec<T>, src: &[T]) -> bool {
    let mut changed = false;
    for item in src {
        if !dst.contains(item) {
            dst.push(item.clone());
            changed = true;
        }
    }
    changed
}

pub(super) fn merge_path_one<T: PartialEq + Clone>(
    dst: &mut Vec<(Vec<SymId>, Vec<T>)>,
    path: &[SymId],
    vals: &[T],
) -> bool {
    if let Some((_, cur)) = dst.iter_mut().find(|(p, _)| p.as_slice() == path) {
        return merge_unique(cur, vals);
    }
    let mut v = Vec::new();
    merge_unique(&mut v, vals);
    if !v.is_empty() {
        dst.push((path.to_vec(), v));
        return true;
    }
    false
}

pub(super) fn merge_path_entries<T: PartialEq + Clone>(
    dst: &mut Vec<(Vec<SymId>, Vec<T>)>,
    src: &[(Vec<SymId>, Vec<T>)],
) -> bool {
    let mut changed = false;
    for (p, vals) in src {
        changed |= merge_path_one(dst, p, vals);
    }
    changed
}
