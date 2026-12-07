//! Strictly iterative path-based sink/callable value-flow evaluator across
//! nested structs, records, `with` updates, lambdas, method/curried returns,
//! and imported struct defaults (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId, RecordField};

use crate::erased::supplied_struct_fields;

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::sink_flow::{merge_strings, merge_u32s, push_unique_str, push_unique_u32};
use super::sink_unresolved::{
    MappedArgSlot, expr_may_name_direct_sink, finish_flow_with, merge_path_entries, merge_path_one,
    project_flow_field, resolve_pun_def,
};
use super::sink_val::is_non_flow_leaf;

/// Maximum tracked nested field-path depth (`o.a.b.c...`) to guarantee bounded
/// `O(1)` path length per expression.
pub(super) const MAX_FIELD_PATH_DEPTH: usize = 16;

pub(super) type PathSinkEntry = (Vec<SymId>, Vec<String>);
pub(super) type PathFnEntry = (Vec<SymId>, Vec<u32>);

/// Pattern or comprehension binder seeded from a source expression at `path`.
#[derive(Clone, Debug)]
pub(super) struct PatFlowBind {
    pub(super) def_id: DefId,
    pub(super) src: ExprId,
    pub(super) path: Vec<SymId>,
}

/// Complete sink/callable value-flow summary computed bottom-up for an expression.
#[derive(Default)]
pub(super) struct ExprFlowVal {
    pub(super) sinks: Vec<String>,
    pub(super) fns: Vec<u32>,
    pub(super) field_sinks: Vec<PathSinkEntry>,
    pub(super) field_fns: Vec<PathFnEntry>,
}

impl ExprFlowVal {
    fn is_empty(&self) -> bool {
        self.sinks.is_empty()
            && self.fns.is_empty()
            && self.field_sinks.is_empty()
            && self.field_fns.is_empty()
    }

    fn merge_from(&mut self, other: &Self) {
        merge_strings(&mut self.sinks, &other.sinks);
        merge_u32s(&mut self.fns, &other.fns);
        merge_path_entries(&mut self.field_sinks, &other.field_sinks);
        merge_path_entries(&mut self.field_fns, &other.field_fns);
    }

    pub(super) fn attach_under_path(&mut self, prefix: &[SymId], child: &Self) {
        if prefix.is_empty() || prefix.len() > MAX_FIELD_PATH_DEPTH {
            return;
        }
        if !child.sinks.is_empty() {
            merge_path_one(&mut self.field_sinks, prefix, &child.sinks);
        }
        if !child.fns.is_empty() {
            merge_path_one(&mut self.field_fns, prefix, &child.fns);
        }
        attach_subpaths(&mut self.field_sinks, prefix, &child.field_sinks);
        attach_subpaths(&mut self.field_fns, prefix, &child.field_fns);
    }
}

fn attach_subpaths<T: PartialEq + Clone>(
    dst: &mut Vec<(Vec<SymId>, Vec<T>)>,
    prefix: &[SymId],
    src: &[(Vec<SymId>, Vec<T>)],
) {
    for (sub, vals) in src {
        if prefix.len() + sub.len() <= MAX_FIELD_PATH_DEPTH {
            let mut full = Vec::with_capacity(prefix.len() + sub.len());
            full.extend_from_slice(prefix);
            full.extend_from_slice(sub);
            merge_path_one(dst, &full, vals);
        }
    }
}

enum FlowWork {
    Visit(ExprId),
    PushVal(ExprFlowVal),
    FinishCall {
        call_eid: ExprId,
        callee: ExprId,
    },
    FinishCtor {
        struct_sym: SymId,
        fields: Vec<SymId>,
        omitted: Vec<SymId>,
    },
    FinishRecord {
        fields: Vec<SymId>,
    },
    FinishField {
        field: SymId,
        allow_fallback: bool,
    },
    FinishWith {
        paths: Vec<Vec<SymId>>,
    },
    Merge(usize),
}

impl TaintBuilder<'_> {
    /// Strictly iterative bottom-up computation of sinks, callable targets, and
    /// nested field flows for `root` with a zero-allocation fast path for leaves.
    pub(super) fn eval_expr_flow(&self, root: ExprId) -> ExprFlowVal {
        if self.effects.is_branch_dead(root) || is_non_flow_leaf(self.ast.expr(root)) {
            return ExprFlowVal::default();
        }
        let mut work = vec![FlowWork::Visit(root)];
        let mut vals: Vec<ExprFlowVal> = Vec::new();
        let mut kids: Vec<ExprId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                FlowWork::Visit(eid) => self.visit_flow_expr(eid, &mut work, &mut vals, &mut kids),
                FlowWork::PushVal(v) => vals.push(v),
                FlowWork::FinishCall { call_eid, callee } => {
                    let cv = vals.pop().unwrap_or_default();
                    vals.push(self.finish_flow_call(call_eid, callee, cv));
                }
                FlowWork::FinishCtor {
                    struct_sym,
                    fields,
                    omitted,
                } => {
                    let out = self.finish_flow_ctor(struct_sym, &fields, &omitted, &mut vals);
                    vals.push(out);
                }
                FlowWork::FinishRecord { fields } => {
                    let start = vals.len().saturating_sub(fields.len());
                    let mut out = ExprFlowVal::default();
                    for (fname, child) in fields.into_iter().zip(vals.drain(start..)) {
                        out.attach_under_path(&[fname], &child);
                    }
                    vals.push(out);
                }
                FlowWork::FinishField {
                    field,
                    allow_fallback,
                } => {
                    let rv = vals.pop().unwrap_or_default();
                    vals.push(project_flow_field(rv, field, allow_fallback));
                }
                FlowWork::FinishWith { paths } => {
                    let out = finish_flow_with(&paths, &mut vals);
                    vals.push(out);
                }
                FlowWork::Merge(n) => {
                    let start = vals.len().saturating_sub(n);
                    let mut acc = ExprFlowVal::default();
                    for v in vals.drain(start..) {
                        acc.merge_from(&v);
                    }
                    vals.push(acc);
                }
            }
        }
        vals.pop().unwrap_or_default()
    }

    fn visit_flow_expr(
        &self,
        eid: ExprId,
        work: &mut Vec<FlowWork>,
        vals: &mut Vec<ExprFlowVal>,
        kids: &mut Vec<ExprId>,
    ) {
        if self.effects.is_branch_dead(eid) {
            vals.push(ExprFlowVal::default());
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            vals.push(ExprFlowVal::default());
            return;
        };
        match expr {
            Expr::Name(sym) => vals.push(self.flow_for_name(eid, *sym)),
            Expr::Lambda { .. } => {
                let mut v = ExprFlowVal::default();
                if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(eid)) {
                    push_unique_u32(&mut v.fns, lnid);
                }
                vals.push(v);
            }
            Expr::Call { callee, args } => {
                if let Some(Expr::Name(s)) = self.ast.expr(*callee)
                    && let Some(order) = self.flows.struct_field_order.get(s)
                {
                    self.schedule_ctor_flow(eid, *s, order, args, work);
                } else {
                    work.push(FlowWork::FinishCall {
                        call_eid: eid,
                        callee: *callee,
                    });
                    work.push(FlowWork::Visit(*callee));
                }
            }
            Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. } => {
                let mut cnids = Vec::new();
                self.resolve_method_nodes(eid, *method, &mut cnids);
                vals.push(self.flow_from_fn_returns(&cnids));
            }
            Expr::Record(fields) => self.schedule_record_flow(eid, fields, work),
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                let allow_fallback = !self.is_structured_value_expr(*receiver);
                work.push(FlowWork::FinishField {
                    field: *field,
                    allow_fallback,
                });
                work.push(FlowWork::Visit(*receiver));
            }
            Expr::With { base, updates } => {
                let paths: Vec<Vec<SymId>> = updates.iter().map(|u| u.path.clone()).collect();
                work.push(FlowWork::FinishWith { paths });
                for u in updates.iter().rev() {
                    work.push(FlowWork::Visit(u.value));
                }
                work.push(FlowWork::Visit(*base));
            }
            _ => {
                kids.clear();
                self.push_flow_children(expr, kids);
                if kids.is_empty() {
                    vals.push(ExprFlowVal::default());
                } else if kids.len() == 1 {
                    work.push(FlowWork::Visit(kids[0]));
                } else {
                    work.push(FlowWork::Merge(kids.len()));
                    for &k in kids.iter().rev() {
                        work.push(FlowWork::Visit(k));
                    }
                }
            }
        }
    }

    fn flow_for_name(&self, eid: ExprId, sym: SymId) -> ExprFlowVal {
        let mut out = ExprFlowVal::default();
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
            out = self.flow_for_def(*d);
        }
        if expr_may_name_direct_sink(self.resolved, eid)
            && let Some(name) = self.interner.resolve(sym)
            && self.config.find_sink(name, false).is_some()
        {
            push_unique_str(&mut out.sinks, name);
        }
        out
    }

    pub(super) fn flow_for_def(&self, def_id: DefId) -> ExprFlowVal {
        let mut out = ExprFlowVal::default();
        self.collect_def_sinks(def_id, &mut out.sinks);
        self.collect_def_fn_targets(def_id, &mut out.fns);
        if let Some(fs) = self.flows.local_field_sinks.get(&def_id) {
            merge_path_entries(&mut out.field_sinks, fs);
        }
        if let Some(ff) = self.flows.local_field_fns.get(&def_id) {
            merge_path_entries(&mut out.field_fns, ff);
        }
        out
    }

    fn finish_flow_call(
        &self,
        call_eid: ExprId,
        callee: ExprId,
        mut cv: ExprFlowVal,
    ) -> ExprFlowVal {
        let mut resolved_nids = Vec::new();
        self.resolve_call_nodes(call_eid, Some(callee), &mut resolved_nids);
        merge_u32s(&mut cv.fns, &resolved_nids);
        self.flow_from_fn_returns(&cv.fns)
    }

    fn flow_from_fn_returns(&self, cnids: &[u32]) -> ExprFlowVal {
        let mut out = ExprFlowVal::default();
        for &cnid in cnids {
            if let Some(s) = self.flows.fn_ret_sinks.get(&cnid) {
                merge_strings(&mut out.sinks, s);
            }
            if let Some(f) = self.flows.fn_ret_fns.get(&cnid) {
                merge_u32s(&mut out.fns, f);
            }
            if let Some(fs) = self.flows.fn_ret_field_sinks.get(&cnid) {
                merge_path_entries(&mut out.field_sinks, fs);
            }
            if let Some(ff) = self.flows.fn_ret_field_fns.get(&cnid) {
                merge_path_entries(&mut out.field_fns, ff);
            }
        }
        out
    }

    fn schedule_ctor_flow(
        &self,
        ctor_eid: ExprId,
        struct_sym: SymId,
        order: &[SymId],
        args: &[CallArg],
        work: &mut Vec<FlowWork>,
    ) {
        let supplied = supplied_struct_fields(order, args);
        let omitted: Vec<SymId> = order
            .iter()
            .copied()
            .filter(|f| !supplied.contains(f))
            .collect();
        let mut mapped_fields = Vec::new();
        let mut arg_sources: Vec<(Option<ExprId>, Option<DefId>)> = Vec::new();
        let mut next_pos = 0usize;
        for (pos, arg) in args.iter().enumerate() {
            let fname = if let Some(lbl) = arg.label {
                lbl
            } else {
                while next_pos < order.len()
                    && args.iter().any(|a| a.label == Some(order[next_pos]))
                {
                    next_pos += 1;
                }
                let Some(&f) = order.get(next_pos) else {
                    continue;
                };
                next_pos += 1;
                f
            };
            mapped_fields.push(fname);
            arg_sources.push((
                arg.value,
                resolve_pun_def(self.resolved, ctor_eid, pos, arg),
            ));
        }
        work.push(FlowWork::FinishCtor {
            struct_sym,
            fields: mapped_fields,
            omitted,
        });
        for (expr_opt, pun_def) in arg_sources.into_iter().rev() {
            if let Some(v) = expr_opt {
                work.push(FlowWork::Visit(v));
            } else if let Some(d) = pun_def {
                work.push(FlowWork::PushVal(self.flow_for_def(d)));
            } else {
                work.push(FlowWork::PushVal(ExprFlowVal::default()));
            }
        }
    }

    fn finish_flow_ctor(
        &self,
        struct_sym: SymId,
        fields: &[SymId],
        omitted: &[SymId],
        vals: &mut Vec<ExprFlowVal>,
    ) -> ExprFlowVal {
        let start = vals.len().saturating_sub(fields.len());
        let mut out = ExprFlowVal::default();
        for (&fname, child) in fields.iter().zip(vals.drain(start..)) {
            out.attach_under_path(&[fname], &child);
        }
        for &fname in omitted {
            let origin = self
                .flows
                .struct_field_origin
                .get(&(struct_sym, fname))
                .copied()
                .unwrap_or((struct_sym, fname));
            let mut def_child = ExprFlowVal::default();
            if let Some(sv) = self.flows.struct_default_sinks.get(&origin) {
                merge_strings(&mut def_child.sinks, sv);
            }
            if let Some(fv) = self.flows.struct_default_fns.get(&origin) {
                merge_u32s(&mut def_child.fns, fv);
            }
            if let Some(fs) = self.flows.struct_default_field_sinks.get(&origin) {
                merge_path_entries(&mut def_child.field_sinks, fs);
            }
            if let Some(ff) = self.flows.struct_default_field_fns.get(&origin) {
                merge_path_entries(&mut def_child.field_fns, ff);
            }
            if !def_child.is_empty() {
                out.attach_under_path(&[fname], &def_child);
            }
        }
        out
    }

    fn schedule_record_flow(
        &self,
        rec_eid: ExprId,
        fields: &[RecordField],
        work: &mut Vec<FlowWork>,
    ) {
        let names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
        let mut sources = Vec::with_capacity(fields.len());
        for (pos, rf) in fields.iter().enumerate() {
            let pun = if rf.value.is_none()
                && let Some(Resolution::Single(d)) =
                    self.resolved.record_field_pun_resolution(rec_eid, pos)
            {
                Some(*d)
            } else {
                None
            };
            sources.push((rf.value, pun));
        }
        work.push(FlowWork::FinishRecord { fields: names });
        for (expr_opt, pun_def) in sources.into_iter().rev() {
            if let Some(v) = expr_opt {
                work.push(FlowWork::Visit(v));
            } else if let Some(d) = pun_def {
                work.push(FlowWork::PushVal(self.flow_for_def(d)));
            } else {
                work.push(FlowWork::PushVal(ExprFlowVal::default()));
            }
        }
    }

    fn is_structured_value_expr(&self, eid: ExprId) -> bool {
        let peeled = self.peel_tail_expr(eid);
        match self.ast.expr(peeled) {
            Some(Expr::Record(_) | Expr::With { .. }) => true,
            Some(Expr::Call { callee, .. }) => matches!(
                self.ast.expr(*callee),
                Some(Expr::Name(s)) if self.flows.struct_field_order.contains_key(s)
            ),
            _ => false,
        }
    }

    /// Collects all fn node IDs reachable directly or inside nested struct
    /// fields of `eid` (for Phase-2 call-graph edge wiring).
    pub(super) fn collect_expr_all_fn_nids(&self, eid: ExprId, out: &mut Vec<u32>) {
        let flow = self.eval_expr_flow(eid);
        merge_u32s(out, &flow.fns);
        for (_, fv) in &flow.field_fns {
            merge_u32s(out, fv);
        }
    }

    /// Collects sinks and callable node IDs at exact `field_path` inside `slot`.
    pub(super) fn collect_slot_path_flows(
        &self,
        slot: MappedArgSlot,
        field_path: &[SymId],
        sinks_out: &mut Vec<String>,
        fns_out: &mut Vec<u32>,
    ) {
        let flow = if let Some(e) = slot.expr {
            self.eval_expr_flow(e)
        } else if let Some(d) = slot.pun_def {
            self.flow_for_def(d)
        } else {
            return;
        };
        for (p, sv) in flow
            .field_sinks
            .iter()
            .filter(|(p, _)| p.as_slice() == field_path)
        {
            let _ = p;
            merge_strings(sinks_out, sv);
        }
        for (p, fv) in flow
            .field_fns
            .iter()
            .filter(|(p, _)| p.as_slice() == field_path)
        {
            let _ = p;
            merge_u32s(fns_out, fv);
        }
    }
}
