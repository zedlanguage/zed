//! Fixed-point flow resolution for sink-valued and callable-valued expressions
//! across conditionals, matches, blocks, struct constructors/defaults, array
//! elements, function return values, and punned arguments (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId, RecordField, StructField};

use crate::erased::supplied_struct_fields;

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::sink_unresolved::resolve_pun_def;

/// Compact container for Phase-1 sink/callable value-flow tables.
#[derive(Default)]
pub(super) struct SinkFlowState {
    pub(super) local_sink_aliases: FastHashMap<DefId, Vec<String>>,
    pub(super) struct_field_order: FastHashMap<SymId, Vec<SymId>>,
    pub(super) struct_default_exprs: Vec<(SymId, SymId, ExprId)>,
    pub(super) struct_default_sinks: FastHashMap<(SymId, SymId), Vec<String>>,
    pub(super) struct_default_fns: FastHashMap<(SymId, SymId), Vec<u32>>,
    pub(super) local_field_sinks: FastHashMap<DefId, Vec<(SymId, Vec<String>)>>,
    pub(super) local_field_fns: FastHashMap<DefId, Vec<(SymId, Vec<u32>)>>,
    pub(super) fn_ret_sinks: FastHashMap<DefId, Vec<String>>,
    pub(super) fn_ret_fns: FastHashMap<DefId, Vec<u32>>,
    pub(super) fn_ret_field_sinks: FastHashMap<DefId, Vec<(SymId, Vec<String>)>>,
    pub(super) fn_ret_field_fns: FastHashMap<DefId, Vec<(SymId, Vec<u32>)>>,
    pub(super) sink_decl_meta_by_name: FastHashMap<String, usize>,
}

pub(super) type FieldFlows = (Vec<(SymId, Vec<String>)>, Vec<(SymId, Vec<u32>)>);

impl TaintBuilder<'_> {
    pub(super) fn collect_struct_decl(
        &mut self,
        name: SymId,
        fields: &[StructField],
        in_cs: bool,
        expr_work: &mut Vec<(ExprId, bool)>,
    ) {
        let mut order = Vec::new();
        for f in fields {
            if let StructField::Typed {
                name: fname,
                default,
                ..
            } = f
            {
                order.push(*fname);
                if let Some(def_e) = default {
                    self.flows.struct_default_exprs.push((name, *fname, *def_e));
                    expr_work.push((*def_e, in_cs));
                }
            }
        }
        self.flows.struct_field_order.insert(name, order);
    }

    /// Resolves local/top-level callable and sink value flows across aliases,
    /// struct defaults/constructors, and function return expressions to fixed point.
    pub(super) fn resolve_all_sink_and_fn_flows(&mut self) {
        self.flows.sink_decl_meta_by_name.clear();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if !meta.is_value_bind && !meta.params.is_empty() {
                self.flows
                    .sink_decl_meta_by_name
                    .entry(meta.name.clone())
                    .or_insert(nid);
            }
        }
        let raw_binds = self.raw_alias_binds.clone();
        let struct_defs = self.flows.struct_default_exprs.clone();
        let fn_bodies: Vec<(DefId, ExprId)> = self
            .nodes
            .iter()
            .filter_map(|m| match (m.key, m.body) {
                (TaintNodeKey::Def(d), Some(b)) if !m.is_value_bind => Some((d, b)),
                _ => None,
            })
            .collect();
        loop {
            let mut changed = false;
            for &(s, f, def_expr) in &struct_defs {
                changed |= self.update_struct_default_flows(s, f, def_expr);
            }
            for &(def_id, value) in &raw_binds {
                changed |= self.update_bind_flows(def_id, value);
            }
            for &(fn_def, body) in &fn_bodies {
                changed |= self.update_fn_ret_flows(fn_def, body);
            }
            if !changed {
                break;
            }
        }
    }

    pub(super) fn find_sink_decl_nid(&self, targets: &[u32], sink_name: &str) -> Option<usize> {
        for &t in targets {
            let meta = &self.nodes[t as usize];
            if !meta.is_value_bind && meta.name == sink_name {
                return Some(t as usize);
            }
        }
        self.find_sink_decl_nid_by_name(sink_name)
    }

    pub(super) fn find_sink_decl_nid_by_name(&self, sink_name: &str) -> Option<usize> {
        self.flows.sink_decl_meta_by_name.get(sink_name).copied()
    }

    fn update_struct_default_flows(&mut self, s: SymId, f: SymId, def_expr: ExprId) -> bool {
        let mut sinks = Vec::new();
        self.collect_expr_sinks(def_expr, false, &mut sinks);
        let mut fns = Vec::new();
        self.collect_expr_fn_targets(def_expr, &mut fns);
        let mut changed = false;
        if !sinks.is_empty() {
            changed |= merge_strings(
                self.flows.struct_default_sinks.entry((s, f)).or_default(),
                &sinks,
            );
        }
        if !fns.is_empty() {
            changed |= merge_u32s(
                self.flows.struct_default_fns.entry((s, f)).or_default(),
                &fns,
            );
        }
        changed
    }

    fn update_bind_flows(&mut self, def_id: DefId, value: ExprId) -> bool {
        let mut sinks = Vec::new();
        self.collect_expr_sinks(value, false, &mut sinks);
        let mut fns = Vec::new();
        self.collect_expr_fn_targets(value, &mut fns);
        let mut changed = merge_nonempty_str(&mut self.flows.local_sink_aliases, def_id, &sinks);
        changed |= merge_nonempty_u32(&mut self.local_fn_aliases, def_id, &fns);
        changed | self.propagate_struct_fields(def_id, value, false)
    }

    fn update_fn_ret_flows(&mut self, fn_def: DefId, body: ExprId) -> bool {
        let mut sinks = Vec::new();
        self.collect_expr_sinks(body, false, &mut sinks);
        let mut fns = Vec::new();
        self.collect_expr_fn_targets(body, &mut fns);
        let mut changed = merge_nonempty_str(&mut self.flows.fn_ret_sinks, fn_def, &sinks);
        changed |= merge_nonempty_u32(&mut self.flows.fn_ret_fns, fn_def, &fns);
        changed | self.propagate_struct_fields(fn_def, body, true)
    }

    fn propagate_struct_fields(&mut self, key: DefId, expr: ExprId, is_fn_ret: bool) -> bool {
        let Some((field_sinks, field_fns)) = self.extract_struct_expr_fields(expr) else {
            return false;
        };
        let (sink_map, fn_map) = if is_fn_ret {
            (
                &mut self.flows.fn_ret_field_sinks,
                &mut self.flows.fn_ret_field_fns,
            )
        } else {
            (
                &mut self.flows.local_field_sinks,
                &mut self.flows.local_field_fns,
            )
        };
        let mut changed = false;
        if !field_sinks.is_empty() {
            changed |= merge_field_sink_entries(sink_map.entry(key).or_default(), &field_sinks);
        }
        if !field_fns.is_empty() {
            changed |= merge_field_fn_entries(fn_map.entry(key).or_default(), &field_fns);
        }
        changed
    }

    pub(super) fn peel_tail_expr(&self, mut eid: ExprId) -> ExprId {
        loop {
            match self.ast.expr(eid) {
                Some(Expr::Block { tail: Some(t), .. }) => eid = *t,
                Some(Expr::Annotated { expr, .. } | Expr::WithFacet { base: expr, .. }) => {
                    eid = *expr;
                }
                _ => return eid,
            }
        }
    }

    pub(super) fn extract_struct_expr_fields(&self, root: ExprId) -> Option<FieldFlows> {
        let mut stack = vec![root];
        let mut visited: FastHashSet<ExprId> = FastHashSet::default();
        let mut fs: Vec<(SymId, Vec<String>)> = Vec::new();
        let mut ff: Vec<(SymId, Vec<u32>)> = Vec::new();
        while let Some(eid) = stack.pop() {
            if !visited.insert(eid) || self.effects.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            match expr {
                Expr::Call { callee, args } => {
                    if let Some(Expr::Name(s)) = self.ast.expr(*callee)
                        && let Some(order) = self.flows.struct_field_order.get(s)
                    {
                        let (cfs, cff) = self.collect_ctor_field_flows(eid, *s, order, args);
                        merge_field_sink_entries(&mut fs, &cfs);
                        merge_field_fn_entries(&mut ff, &cff);
                    } else if let Some(Resolution::Single(fn_d)) =
                        self.resolved.expr_resolution(*callee)
                    {
                        if let Some(entries) = self.flows.fn_ret_field_sinks.get(fn_d) {
                            merge_field_sink_entries(&mut fs, entries);
                        }
                        if let Some(entries) = self.flows.fn_ret_field_fns.get(fn_d) {
                            merge_field_fn_entries(&mut ff, entries);
                        }
                    }
                }
                Expr::Record(fields) => {
                    let (rfs, rff) = self.collect_record_field_flows(eid, fields);
                    merge_field_sink_entries(&mut fs, &rfs);
                    merge_field_fn_entries(&mut ff, &rff);
                }
                Expr::Name(_) => {
                    if let Some(Resolution::Single(src_d)) = self.resolved.expr_resolution(eid) {
                        if let Some(entries) = self.flows.local_field_sinks.get(src_d) {
                            merge_field_sink_entries(&mut fs, entries);
                        }
                        if let Some(entries) = self.flows.local_field_fns.get(src_d) {
                            merge_field_fn_entries(&mut ff, entries);
                        }
                    }
                }
                _ => self.push_flow_children(expr, &mut stack),
            }
        }
        (!fs.is_empty() || !ff.is_empty()).then_some((fs, ff))
    }

    fn collect_ctor_field_flows(
        &self,
        ctor_eid: ExprId,
        struct_sym: SymId,
        order: &[SymId],
        args: &[CallArg],
    ) -> FieldFlows {
        let mut fs = Vec::new();
        let mut ff = Vec::new();
        let supplied = supplied_struct_fields(order, args);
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
            let mut sv = Vec::new();
            let mut fv = Vec::new();
            if let Some(v) = arg.value {
                self.collect_expr_sinks(v, false, &mut sv);
                self.collect_expr_fn_targets(v, &mut fv);
            } else if let Some(d) = resolve_pun_def(self.resolved, ctor_eid, pos, arg) {
                self.collect_def_sinks(d, &mut sv);
                self.collect_def_fn_targets(d, &mut fv);
            }
            if !sv.is_empty() {
                fs.push((fname, sv));
            }
            if !fv.is_empty() {
                ff.push((fname, fv));
            }
        }
        for &fname in order {
            if !supplied.contains(&fname) {
                if let Some(sv) = self.flows.struct_default_sinks.get(&(struct_sym, fname)) {
                    fs.push((fname, sv.clone()));
                }
                if let Some(fv) = self.flows.struct_default_fns.get(&(struct_sym, fname)) {
                    ff.push((fname, fv.clone()));
                }
            }
        }
        (fs, ff)
    }

    fn collect_record_field_flows(&self, rec_eid: ExprId, fields: &[RecordField]) -> FieldFlows {
        let mut fs = Vec::new();
        let mut ff = Vec::new();
        for (pos, rf) in fields.iter().enumerate() {
            let mut sv = Vec::new();
            let mut fv = Vec::new();
            if let Some(v) = rf.value {
                self.collect_expr_sinks(v, false, &mut sv);
                self.collect_expr_fn_targets(v, &mut fv);
            } else if let Some(Resolution::Single(d)) =
                self.resolved.record_field_pun_resolution(rec_eid, pos)
            {
                self.collect_def_sinks(*d, &mut sv);
                self.collect_def_fn_targets(*d, &mut fv);
            }
            if !sv.is_empty() {
                fs.push((rf.name, sv));
            }
            if !fv.is_empty() {
                ff.push((rf.name, fv));
            }
        }
        (fs, ff)
    }
}

fn merge_field_sink_entries(
    dst: &mut Vec<(SymId, Vec<String>)>,
    src: &[(SymId, Vec<String>)],
) -> bool {
    let mut changed = false;
    for (fname, sv) in src {
        if let Some((_, cur)) = dst.iter_mut().find(|(f, _)| *f == *fname) {
            changed |= merge_strings(cur, sv);
        } else {
            let mut v = Vec::new();
            merge_strings(&mut v, sv);
            if !v.is_empty() {
                dst.push((*fname, v));
                changed = true;
            }
        }
    }
    changed
}

fn merge_field_fn_entries(dst: &mut Vec<(SymId, Vec<u32>)>, src: &[(SymId, Vec<u32>)]) -> bool {
    let mut changed = false;
    for (fname, fv) in src {
        if let Some((_, cur)) = dst.iter_mut().find(|(f, _)| *f == *fname) {
            changed |= merge_u32s(cur, fv);
        } else {
            let mut v = Vec::new();
            merge_u32s(&mut v, fv);
            if !v.is_empty() {
                dst.push((*fname, v));
                changed = true;
            }
        }
    }
    changed
}

fn merge_nonempty_str(
    map: &mut FastHashMap<DefId, Vec<String>>,
    key: DefId,
    vals: &[String],
) -> bool {
    !vals.is_empty() && merge_strings(map.entry(key).or_default(), vals)
}

fn merge_nonempty_u32(map: &mut FastHashMap<DefId, Vec<u32>>, key: DefId, vals: &[u32]) -> bool {
    !vals.is_empty() && merge_u32s(map.entry(key).or_default(), vals)
}

pub(super) fn push_unique_str(out: &mut Vec<String>, name: &str) {
    if !out.iter().any(|s| s == name) {
        out.push(name.to_owned());
    }
}

pub(super) fn merge_strings(dst: &mut Vec<String>, src: &[String]) -> bool {
    let mut changed = false;
    for s in src {
        if !dst.iter().any(|cur| cur == s) {
            dst.push(s.clone());
            changed = true;
        }
    }
    changed
}

pub(super) fn push_unique_u32(out: &mut Vec<u32>, val: u32) {
    if !out.contains(&val) {
        out.push(val);
    }
}

pub(super) fn merge_u32s(dst: &mut Vec<u32>, src: &[u32]) -> bool {
    let mut changed = false;
    for &v in src {
        if !dst.contains(&v) {
            dst.push(v);
            changed = true;
        }
    }
    changed
}
