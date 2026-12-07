//! Field-path peeling across `Expr::With`, `ParamPathBind` extraction, pattern
//! parameter-path destructuring, `ExprFlowVal` path projection, and polymorphic
//! call-argument flow instantiation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Pat, PatId, RecordField};

use crate::erased::supplied_struct_fields;

use super::analyze::TaintBuilder;
use super::param_flow::{
    ParamPathBind, apply_param_ret_flows, project_param_refs_field, project_param_refs_path,
};
use super::sink_demand::map_call_arg_param_indices;
use super::sink_nested::{ExprFlowVal, FlowWork, MAX_FIELD_PATH_DEPTH};
use super::sink_unresolved::resolve_pun_def;
use super::transfer::TaintVal;
use super::{merge_path_entries, merge_path_one, merge_strings, merge_u32s, merge_unique};

impl TaintBuilder<'_> {
    /// Peels nested `.field` / `?.field` suffixes and unmodified `Expr::With`
    /// overlays off `eid`, returning `(base, path, overwritten_relative_paths)`.
    pub(super) fn peel_field_chain_full(
        &self,
        mut eid: ExprId,
    ) -> (ExprId, Vec<SymId>, Vec<Vec<SymId>>) {
        let mut rev: Vec<SymId> = Vec::new();
        let mut overwritten: Vec<Vec<SymId>> = Vec::new();
        loop {
            let peeled = self.peel_tail_expr(eid);
            match self.ast.expr(peeled) {
                Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
                    rev.push(*field);
                    eid = *receiver;
                }
                Some(Expr::With { base, updates }) => {
                    let fwd: Vec<SymId> = rev.iter().rev().copied().collect();
                    if !fwd.is_empty()
                        && let Some(u) = updates
                            .iter()
                            .rev()
                            .find(|u| !u.path.is_empty() && fwd.starts_with(&u.path))
                    {
                        rev.truncate(rev.len() - u.path.len());
                        eid = u.value;
                        continue;
                    }
                    for u in updates {
                        if !u.path.is_empty() && u.path.starts_with(&fwd) {
                            let rel = u.path[fwd.len()..].to_vec();
                            if !rel.is_empty() {
                                overwritten.push(rel);
                            }
                        }
                    }
                    eid = *base;
                }
                _ => {
                    rev.reverse();
                    return (peeled, rev, overwritten);
                }
            }
        }
    }

    /// Extracts a [`ParamPathBind`] for binding `local i = rhs`, preserving
    /// any relative subpaths overwritten by `with { ... }`.
    pub(super) fn extract_param_path_bind(
        &self,
        expr_id: ExprId,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> Option<ParamPathBind> {
        let (base, suffix, mut overwritten) = self.peel_field_chain_full(expr_id);
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(base)
            && let Some(prev) = param_paths.get(d)
        {
            if prev.overwritten.iter().any(|ov| suffix.starts_with(ov))
                || prev.prefix.len() + suffix.len() > MAX_FIELD_PATH_DEPTH
            {
                return None;
            }
            for ov in &prev.overwritten {
                if ov.starts_with(&suffix) {
                    let rel = ov[suffix.len()..].to_vec();
                    if !rel.is_empty() {
                        overwritten.push(rel);
                    }
                }
            }
            let mut prefix = prev.prefix.clone();
            prefix.extend(suffix);
            return Some(ParamPathBind {
                pmask: prev.pmask,
                prefix,
                overwritten,
            });
        }
        let bv = self.live_val(base, expr_vals);
        (bv.param_mask != 0
            && (!suffix.is_empty() || !overwritten.is_empty())
            && suffix.len() <= MAX_FIELD_PATH_DEPTH)
            .then_some(ParamPathBind {
                pmask: bv.param_mask,
                prefix: suffix,
                overwritten,
            })
    }

    /// Extracts `(param_mask, field_path)` when `expr_id` reads a callable or
    /// nested struct field derived from an enclosing parameter (`O-B6`).
    pub(super) fn extract_param_field_access(
        &self,
        expr_id: ExprId,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> Option<(u64, Vec<SymId>)> {
        let (base, suffix, _) = self.peel_field_chain_full(expr_id);
        if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(base)
            && let Some(prev) = param_paths.get(d)
        {
            if prev.overwritten.iter().any(|ov| suffix.starts_with(ov)) {
                return None;
            }
            if prev.prefix.len() + suffix.len() <= MAX_FIELD_PATH_DEPTH {
                let mut combined = prev.prefix.clone();
                combined.extend(suffix);
                return Some((prev.pmask, combined));
            }
            return None;
        }
        let bv = self.live_val(base, expr_vals);
        (bv.param_mask != 0 && suffix.len() <= MAX_FIELD_PATH_DEPTH)
            .then_some((bv.param_mask, suffix))
    }

    /// Records parameter field-path bindings introduced by destructuring `pat`
    /// against `src` (`match h { H(f: cb) -> cb(u) }`).
    pub(super) fn bind_match_param_paths(
        &self,
        pat: PatId,
        src: ExprId,
        param_paths: &mut FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        let Some((pmask, base_path)) = self.extract_param_field_access(src, param_paths, expr_vals)
        else {
            return;
        };
        let mut stack = vec![(pat, base_path)];
        while let Some((pid, path)) = stack.pop() {
            let span = self.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
            let Some(p) = self.ast.pat(pid) else {
                continue;
            };
            match p {
                Pat::Name(sym)
                | Pat::Is {
                    binder: Some(sym), ..
                } if !path.is_empty() => {
                    if let Some(&d) = self.binder_defs.get(&(*sym, span)) {
                        param_paths.insert(
                            d,
                            ParamPathBind {
                                pmask,
                                prefix: path,
                                overwritten: Vec::new(),
                            },
                        );
                    }
                }
                Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                    for f in fields {
                        if path.len() >= MAX_FIELD_PATH_DEPTH {
                            continue;
                        }
                        let mut sub = path.clone();
                        sub.push(f.name);
                        if let Some(sp) = f.pat {
                            stack.push((sp, sub));
                        } else if let Some(&d) = self.binder_defs.get(&(f.name, f.span)) {
                            param_paths.insert(
                                d,
                                ParamPathBind {
                                    pmask,
                                    prefix: sub,
                                    overwritten: Vec::new(),
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Instantiates constant returns and `fn_ret_param_flows` of `cnids`
    /// against drained call-argument flows (`C-B5`).
    pub(super) fn finish_flow_call_args(
        &self,
        call_eid: ExprId,
        cnids: &[u32],
        arg_count: usize,
        param_offset: usize,
        vals: &mut Vec<ExprFlowVal>,
    ) -> ExprFlowVal {
        let start = vals.len().saturating_sub(arg_count);
        let arg_flows: Vec<ExprFlowVal> = vals.drain(start..).collect();
        let mut out = self.flow_from_fn_returns(cnids);
        let call_args: &[CallArg] = match self.ast.expr(call_eid) {
            Some(
                Expr::Call { args, .. }
                | Expr::MethodCall { args, .. }
                | Expr::MutMethodCall { args, .. },
            ) => args,
            _ => &[],
        };
        for &cnid in cnids {
            let Some(pflows) = self.flows.fn_ret_param_flows.get(&cnid) else {
                continue;
            };
            if pflows.is_empty() {
                continue;
            }
            let meta = &self.nodes[cnid as usize];
            let param_indices = if call_args.is_empty() && arg_count > param_offset {
                (param_offset..arg_count).collect()
            } else {
                map_call_arg_param_indices(meta, call_args, param_offset)
            };
            let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
            let slot_count = meta.params.len().max(arg_count).max(max_idx);
            let mut supplied = vec![false; slot_count];
            let mut slot_flows: Vec<ExprFlowVal> =
                (0..slot_count).map(|_| ExprFlowVal::default()).collect();
            for idx in 0..param_offset.min(arg_flows.len()) {
                supplied[idx] = true;
                slot_flows[idx].merge_from(&arg_flows[idx]);
            }
            for (pos, &pidx) in param_indices.iter().enumerate() {
                if let Some(af) = arg_flows.get(pos + param_offset)
                    && pidx < slot_count
                {
                    supplied[pidx] = true;
                    slot_flows[pidx].merge_from(af);
                }
            }
            for (pidx, p) in meta.params.iter().enumerate() {
                if pidx < slot_count
                    && !supplied[pidx]
                    && let Some(dnid) = p.default_nid
                {
                    let mut df = self.flow_from_fn_returns(&[dnid]);
                    if let Some(dpf) = self.flows.fn_ret_param_flows.get(&dnid) {
                        apply_param_ret_flows(dpf, &slot_flows[..pidx], &mut df);
                    }
                    slot_flows[pidx].merge_from(&df);
                }
            }
            apply_param_ret_flows(pflows, &slot_flows, &mut out);
        }
        out
    }

    pub(super) fn schedule_ctor_flow(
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

    pub(super) fn finish_flow_ctor(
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

    pub(super) fn schedule_record_flow(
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
}

pub(super) fn project_flow_field(
    rv: ExprFlowVal,
    field: SymId,
    allow_fallback: bool,
) -> ExprFlowVal {
    let had_fields =
        !rv.field_sinks.is_empty() || !rv.field_fns.is_empty() || !rv.field_param_refs.is_empty();
    let mut out = ExprFlowVal::default();
    project_entries_by_path(
        &rv.field_sinks,
        &[field],
        &mut out.sinks,
        &mut out.field_sinks,
    );
    project_entries_by_path(&rv.field_fns, &[field], &mut out.fns, &mut out.field_fns);
    project_param_refs_field(
        &rv.param_refs,
        &rv.field_param_refs,
        field,
        &mut out.param_refs,
        &mut out.field_param_refs,
    );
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
    let keep = |p: &Vec<SymId>| !paths.iter().any(|up| !up.is_empty() && p.starts_with(up));
    let mut out = ExprFlowVal {
        sinks: Vec::new(),
        fns: Vec::new(),
        field_sinks: base
            .field_sinks
            .into_iter()
            .filter(|(p, _)| keep(p))
            .collect(),
        field_fns: base
            .field_fns
            .into_iter()
            .filter(|(p, _)| keep(p))
            .collect(),
        param_refs: Vec::new(),
        field_param_refs: base
            .field_param_refs
            .into_iter()
            .filter(|(p, _)| keep(p))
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
            param_refs: flow.param_refs.clone(),
            field_param_refs: flow.field_param_refs.clone(),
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
    project_param_refs_path(
        &flow.param_refs,
        &flow.field_param_refs,
        path,
        &mut out.param_refs,
        &mut out.field_param_refs,
    );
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
