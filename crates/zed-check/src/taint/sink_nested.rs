//! Strictly iterative path-based sink/callable value-flow evaluator across
//! nested structs, records, `with` updates, lambdas, method/curried returns,
//! and imported struct defaults (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::field_flow::{finish_flow_with, project_flow_field};
use super::param_flow::{
    ParamFlowRef, PathParamEntry, collect_block_exposed_and_returns, collect_loop_flow_fields,
};
use super::sink_unresolved::{expr_may_name_direct_sink, resolve_pun_def};
use super::sink_val::is_non_flow_leaf;
use super::{merge_path_entries, merge_u32s, merge_unique, push_unique_str, push_unique_u32};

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
    pub(super) owner_nid: Option<u32>,
}

/// Complete sink/callable value-flow summary computed bottom-up for an expression.
#[derive(Default)]
pub(super) struct ExprFlowVal {
    pub(super) sinks: Vec<String>,
    pub(super) fns: Vec<u32>,
    pub(super) field_sinks: Vec<PathSinkEntry>,
    pub(super) field_fns: Vec<PathFnEntry>,
    pub(super) param_refs: Vec<ParamFlowRef>,
    pub(super) field_param_refs: Vec<PathParamEntry>,
}

pub(super) enum FlowWork {
    Visit(ExprId),
    PushVal(ExprFlowVal),
    FinishCall {
        call_eid: ExprId,
        callee: ExprId,
    },
    FinishCallArgs {
        call_eid: ExprId,
        cnids: Vec<u32>,
        arg_count: usize,
        param_offset: usize,
    },
    FinishCtor {
        struct_sym: SymId,
        fields: Vec<SymId>,
        omitted: Vec<SymId>,
    },
    FinishRecord {
        fields: Vec<SymId>,
    },
    FinishFieldsAndRoots {
        fields: Vec<SymId>,
        root_count: usize,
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
        self.eval_expr_flow_in(root, None)
    }

    /// Evaluates expression value flow with optional enclosing callable `cur_fn_nid`
    /// so `Expr::This` inside methods binds parameter 0 (`C-B5`).
    pub(super) fn eval_expr_flow_in(&self, root: ExprId, cur_fn_nid: Option<u32>) -> ExprFlowVal {
        if self.effects.is_branch_dead(root) || is_non_flow_leaf(self.ast.expr(root)) {
            return ExprFlowVal::default();
        }
        let mut work = vec![FlowWork::Visit(root)];
        let mut vals: Vec<ExprFlowVal> = Vec::new();
        let mut kids: Vec<ExprId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                FlowWork::Visit(eid) => {
                    self.visit_flow_expr(eid, cur_fn_nid, &mut work, &mut vals, &mut kids);
                }
                FlowWork::PushVal(v) => vals.push(v),
                FlowWork::FinishCall { call_eid, callee } => {
                    let cv = vals.pop().unwrap_or_default();
                    self.finish_flow_call(call_eid, callee, cv, &mut work, &mut vals);
                }
                other => self.finish_flow_step(other, &mut vals),
            }
        }
        vals.pop().unwrap_or_default()
    }

    fn finish_flow_step(&self, step: FlowWork, vals: &mut Vec<ExprFlowVal>) {
        match step {
            FlowWork::FinishCallArgs {
                call_eid,
                cnids,
                arg_count,
                param_offset,
            } => {
                let out =
                    self.finish_flow_call_args(call_eid, &cnids, arg_count, param_offset, vals);
                vals.push(out);
            }
            FlowWork::FinishCtor {
                struct_sym,
                fields,
                omitted,
            } => {
                let out = self.finish_flow_ctor(struct_sym, &fields, &omitted, vals);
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
            FlowWork::FinishFieldsAndRoots { fields, root_count } => {
                let start = vals.len().saturating_sub(fields.len() + root_count);
                let mut drained = vals.drain(start..);
                let mut out = ExprFlowVal::default();
                for fname in fields {
                    if let Some(child) = drained.next() {
                        out.attach_under_path(&[fname], &child);
                    }
                }
                for rv in drained {
                    out.merge_from(&rv);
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
                let out = finish_flow_with(&paths, vals);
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
            FlowWork::Visit(_) | FlowWork::PushVal(_) | FlowWork::FinishCall { .. } => {}
        }
    }

    fn visit_flow_expr(
        &self,
        eid: ExprId,
        cur_fn_nid: Option<u32>,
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
            Expr::This => {
                let mut v = ExprFlowVal::default();
                if let Some(owner_nid) = cur_fn_nid {
                    v.param_refs.push(ParamFlowRef {
                        owner_nid,
                        param_idx: 0,
                        src_path: Vec::new(),
                    });
                }
                vals.push(v);
            }
            Expr::Lambda { .. } => {
                let mut v = ExprFlowVal::default();
                if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(eid)) {
                    push_unique_u32(&mut v.fns, lnid);
                }
                vals.push(v);
            }
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::InfixCall { .. } => self.visit_flow_call_expr(eid, expr, work, vals),
            Expr::Block { stmts, tail: None } => {
                let (fields, roots) = collect_block_exposed_and_returns(self.ast, stmts);
                schedule_fields_and_roots(fields, roots, work, vals);
            }
            Expr::Loop { body, .. } => {
                let (fields, roots) = collect_loop_flow_fields(self.ast, self.interner, *body);
                schedule_fields_and_roots(fields, roots, work, vals);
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
                schedule_merged_kids(kids, work, vals);
            }
        }
    }

    fn visit_flow_call_expr(
        &self,
        eid: ExprId,
        expr: &Expr,
        work: &mut Vec<FlowWork>,
        vals: &mut Vec<ExprFlowVal>,
    ) {
        match expr {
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
            Expr::MethodCall {
                receiver,
                method,
                args,
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => {
                let mut cnids = Vec::new();
                self.resolve_method_nodes(eid, *method, &mut cnids);
                if self.any_fn_has_param_ret_flows(&cnids) {
                    self.schedule_call_arg_visits(eid, cnids, Some(*receiver), args, 1, work);
                } else {
                    vals.push(self.flow_from_fn_returns(&cnids));
                }
            }
            Expr::InfixCall { op, lhs, rhs } => {
                let mut cnids = Vec::new();
                self.resolve_call_nodes(eid, None, &mut cnids);
                if cnids.is_empty()
                    && let Some(cands) = self.fn_defs.get(op)
                {
                    cnids.extend(cands.iter().copied());
                }
                if self.any_fn_has_param_ret_flows(&cnids) {
                    work.push(FlowWork::FinishCallArgs {
                        call_eid: eid,
                        cnids,
                        arg_count: 2,
                        param_offset: 0,
                    });
                    work.push(FlowWork::Visit(*rhs));
                    work.push(FlowWork::Visit(*lhs));
                } else {
                    vals.push(self.flow_from_fn_returns(&cnids));
                }
            }
            _ => {}
        }
    }

    fn any_fn_has_param_ret_flows(&self, cnids: &[u32]) -> bool {
        cnids.iter().any(|c| {
            self.flows
                .fn_ret_param_flows
                .get(c)
                .is_some_and(|v| !v.is_empty())
        })
    }

    fn schedule_call_arg_visits(
        &self,
        call_eid: ExprId,
        cnids: Vec<u32>,
        receiver: Option<ExprId>,
        args: &[CallArg],
        param_offset: usize,
        work: &mut Vec<FlowWork>,
    ) {
        let arg_count = args.len() + usize::from(receiver.is_some());
        work.push(FlowWork::FinishCallArgs {
            call_eid,
            cnids,
            arg_count,
            param_offset,
        });
        for (pos, arg) in args.iter().enumerate().rev() {
            if let Some(v) = arg.value {
                work.push(FlowWork::Visit(v));
            } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, pos, arg) {
                work.push(FlowWork::PushVal(self.flow_for_def(d)));
            } else {
                work.push(FlowWork::PushVal(ExprFlowVal::default()));
            }
        }
        if let Some(recv) = receiver {
            work.push(FlowWork::Visit(recv));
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
        if let Some(&(owner_nid, param_idx)) = self.flows.param_def_owner.get(&def_id) {
            merge_unique(
                &mut out.param_refs,
                &[ParamFlowRef {
                    owner_nid,
                    param_idx,
                    src_path: Vec::new(),
                }],
            );
        }
        if let Some(pr) = self.flows.local_param_refs.get(&def_id) {
            merge_unique(&mut out.param_refs, pr);
        }
        if let Some(fpr) = self.flows.local_field_param_refs.get(&def_id) {
            merge_path_entries(&mut out.field_param_refs, fpr);
        }
        out
    }

    fn finish_flow_call(
        &self,
        call_eid: ExprId,
        callee: ExprId,
        mut cv: ExprFlowVal,
        work: &mut Vec<FlowWork>,
        vals: &mut Vec<ExprFlowVal>,
    ) {
        let mut resolved_nids = Vec::new();
        self.resolve_call_nodes(call_eid, Some(callee), &mut resolved_nids);
        merge_u32s(&mut cv.fns, &resolved_nids);
        if self.any_fn_has_param_ret_flows(&cv.fns)
            && let Some(Expr::Call { args, .. }) = self.ast.expr(call_eid)
        {
            self.schedule_call_arg_visits(call_eid, cv.fns, None, args, 0, work);
        } else {
            vals.push(self.flow_from_fn_returns(&cv.fns));
        }
    }

    fn is_structured_value_expr(&self, eid: ExprId) -> bool {
        let peeled = self.peel_tail_expr(eid);
        match self.ast.expr(peeled) {
            Some(
                Expr::Record(_)
                | Expr::With { .. }
                | Expr::Loop { .. }
                | Expr::Block { tail: None, .. },
            ) => true,
            Some(Expr::Call { callee, .. }) => matches!(
                self.ast.expr(*callee),
                Some(Expr::Name(s)) if self.flows.struct_field_order.contains_key(s)
            ),
            _ => false,
        }
    }
}

fn schedule_fields_and_roots(
    fields: Vec<(SymId, ExprId)>,
    roots: Vec<ExprId>,
    work: &mut Vec<FlowWork>,
    vals: &mut Vec<ExprFlowVal>,
) {
    if fields.is_empty() && roots.is_empty() {
        vals.push(ExprFlowVal::default());
        return;
    }
    let names: Vec<SymId> = fields.iter().map(|&(s, _)| s).collect();
    work.push(FlowWork::FinishFieldsAndRoots {
        fields: names,
        root_count: roots.len(),
    });
    for r in roots.into_iter().rev() {
        work.push(FlowWork::Visit(r));
    }
    for (_, e) in fields.into_iter().rev() {
        work.push(FlowWork::Visit(e));
    }
}

fn schedule_merged_kids(kids: &[ExprId], work: &mut Vec<FlowWork>, vals: &mut Vec<ExprFlowVal>) {
    match kids {
        [] => vals.push(ExprFlowVal::default()),
        [one] => work.push(FlowWork::Visit(*one)),
        many => {
            work.push(FlowWork::Merge(many.len()));
            for &k in many.iter().rev() {
                work.push(FlowWork::Visit(k));
            }
        }
    }
}
