//! Unresolved/external higher-order sink/wrapper dispatch, canonical
//! receiver/argument slot mapping (including punned arguments), and direct
//! sink-callee guards (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Stmt};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::sink_demand::map_call_arg_param_indices;
use super::sink_flow::{merge_strings, merge_u32s, push_unique_str, push_unique_u32};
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
            TaintNodeKey::Def(_) | TaintNodeKey::TopDecl(_) => None,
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

    /// Collects every sink name that `root` may evaluate to (direct name, local/top
    /// alias, conditional/match/block/array/index/field/call-return).
    pub(super) fn collect_expr_sinks(&self, root: ExprId, is_method: bool, out: &mut Vec<String>) {
        let mut stack = vec![root];
        let mut visited: FastHashSet<ExprId> = FastHashSet::default();
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid) || self.effects.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            match expr {
                Expr::Name(sym) => {
                    if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
                        self.collect_def_sinks(*d, out);
                    }
                    if expr_may_name_direct_sink(self.resolved, eid)
                        && let Some(name) = self.interner.resolve(*sym)
                        && self.config.find_sink(name, is_method).is_some()
                    {
                        push_unique_str(out, name);
                    }
                }
                Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                    self.collect_field_sinks(*receiver, *field, out, &mut stack);
                }
                Expr::Call { callee, .. } => {
                    if let Some(Resolution::Single(fn_d)) = self.resolved.expr_resolution(*callee)
                        && let Some(ret) = self.flows.fn_ret_sinks.get(fn_d)
                    {
                        merge_strings(out, ret);
                    }
                }
                _ => self.push_flow_children(expr, &mut stack),
            }
        }
    }

    /// Collects every callable node ID (`Def` or `Lambda`) that `root` may evaluate to.
    pub(super) fn collect_expr_fn_targets(&self, root: ExprId, out: &mut Vec<u32>) {
        let mut stack = vec![root];
        let mut visited: FastHashSet<ExprId> = FastHashSet::default();
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid) || self.effects.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            match expr {
                Expr::Lambda { .. } => {
                    if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(eid)) {
                        push_unique_u32(out, lnid);
                    }
                }
                Expr::Name(_) => {
                    if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
                        self.collect_def_fn_targets(*d, out);
                    }
                }
                Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                    self.collect_field_fns(*receiver, *field, out, &mut stack);
                }
                Expr::Call { callee, .. } => {
                    if let Some(Resolution::Single(fn_d)) = self.resolved.expr_resolution(*callee)
                        && let Some(ret) = self.flows.fn_ret_fns.get(fn_d)
                    {
                        merge_u32s(out, ret);
                    }
                }
                _ => self.push_flow_children(expr, &mut stack),
            }
        }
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

    fn collect_field_sinks(
        &self,
        receiver: ExprId,
        field: SymId,
        out: &mut Vec<String>,
        stack: &mut Vec<ExprId>,
    ) {
        let peeled = self.peel_tail_expr(receiver);
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(peeled)
            && let Some(entries) = self.flows.local_field_sinks.get(d)
            && let Some((_, sv)) = entries.iter().find(|(f, _)| *f == field)
        {
            merge_strings(out, sv);
            return;
        }
        if let Some((fs, _)) = self.extract_struct_expr_fields(peeled) {
            for (fname, sv) in fs {
                if fname == field {
                    merge_strings(out, &sv);
                }
            }
            return;
        }
        stack.push(receiver);
    }

    fn collect_field_fns(
        &self,
        receiver: ExprId,
        field: SymId,
        out: &mut Vec<u32>,
        stack: &mut Vec<ExprId>,
    ) {
        let peeled = self.peel_tail_expr(receiver);
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(peeled)
            && let Some(entries) = self.flows.local_field_fns.get(d)
            && let Some((_, fv)) = entries.iter().find(|(f, _)| *f == field)
        {
            merge_u32s(out, fv);
            return;
        }
        if let Some((_, ff)) = self.extract_struct_expr_fields(peeled) {
            for (fname, fv) in ff {
                if fname == field {
                    merge_u32s(out, &fv);
                }
            }
            return;
        }
        stack.push(receiver);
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
}

#[expect(
    clippy::too_many_arguments,
    reason = "slot builder maps receiver and explicit/punned call arguments onto canonical callee parameter indices"
)]
pub(super) fn build_mapped_slots(
    meta: &CallableMeta,
    resolved: &zed_resolve::ResolvedUnit,
    call_eid: ExprId,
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
            pun_def: None,
            val: TaintVal::CLEAN,
            span: recv_span,
        };
        slot_count
    ];
    for idx in 0..param_offset.min(arg_vals.len()) {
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
            slots[pidx] = MappedArgSlot {
                expr: arg.value,
                pun_def: resolve_pun_def(resolved, call_eid, pos, arg),
                val: av,
                span: arg.span,
            };
        }
    }
    slots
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
