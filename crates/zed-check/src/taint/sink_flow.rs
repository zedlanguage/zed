//! Fixed-point flow resolution for sink-valued and callable-valued expressions
//! across conditionals, matches, comprehensions, blocks, nested structs/imports,
//! `with` updates, lambdas, methods, and struct-parameter field paths (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Expr, ExprId, Pat, PatId, StructField};

use crate::struct_import::UnitStructTable;

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::field_flow::project_flow_by_path;
use super::param_flow::{
    FnParamRetFlow, ParamFlowRef, PathParamEntry, attach_param_refs_under_path,
    extract_fn_param_ret_flows,
};
use super::sink_nested::{
    ExprFlowVal, MAX_FIELD_PATH_DEPTH, PatFlowBind, PathFnEntry, PathSinkEntry,
};
use super::transfer::extract_ast_type_taint;
use super::{merge_path_entries, merge_path_one, merge_strings, merge_u32s, merge_unique};

impl ExprFlowVal {
    pub(super) fn is_empty(&self) -> bool {
        self.sinks.is_empty()
            && self.fns.is_empty()
            && self.field_sinks.is_empty()
            && self.field_fns.is_empty()
            && self.param_refs.is_empty()
            && self.field_param_refs.is_empty()
    }

    pub(super) fn merge_from(&mut self, other: &Self) {
        merge_strings(&mut self.sinks, &other.sinks);
        merge_u32s(&mut self.fns, &other.fns);
        merge_path_entries(&mut self.field_sinks, &other.field_sinks);
        merge_path_entries(&mut self.field_fns, &other.field_fns);
        merge_unique(&mut self.param_refs, &other.param_refs);
        merge_path_entries(&mut self.field_param_refs, &other.field_param_refs);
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
        attach_param_refs_under_path(
            &mut self.field_param_refs,
            prefix,
            &child.param_refs,
            &child.field_param_refs,
        );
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

/// Compact container for Phase-1 sink/callable value-flow tables.
#[derive(Default)]
pub(super) struct SinkFlowState {
    pub(super) local_sink_aliases: FastHashMap<DefId, Vec<String>>,
    pub(super) struct_field_order: FastHashMap<SymId, Vec<SymId>>,
    pub(super) struct_field_origin: FastHashMap<(SymId, SymId), (SymId, SymId)>,
    pub(super) struct_default_nodes: FastHashMap<(SymId, SymId), u32>,
    pub(super) struct_default_exprs: Vec<(SymId, SymId, ExprId)>,
    pub(super) struct_default_sinks: FastHashMap<(SymId, SymId), Vec<String>>,
    pub(super) struct_default_fns: FastHashMap<(SymId, SymId), Vec<u32>>,
    pub(super) struct_default_field_sinks: FastHashMap<(SymId, SymId), Vec<PathSinkEntry>>,
    pub(super) struct_default_field_fns: FastHashMap<(SymId, SymId), Vec<PathFnEntry>>,
    pub(super) local_field_sinks: FastHashMap<DefId, Vec<PathSinkEntry>>,
    pub(super) local_field_fns: FastHashMap<DefId, Vec<PathFnEntry>>,
    pub(super) param_def_owner: FastHashMap<DefId, (u32, usize)>,
    pub(super) local_param_refs: FastHashMap<DefId, Vec<ParamFlowRef>>,
    pub(super) local_field_param_refs: FastHashMap<DefId, Vec<PathParamEntry>>,
    pub(super) fn_ret_sinks: FastHashMap<u32, Vec<String>>,
    pub(super) fn_ret_fns: FastHashMap<u32, Vec<u32>>,
    pub(super) fn_ret_field_sinks: FastHashMap<u32, Vec<PathSinkEntry>>,
    pub(super) fn_ret_field_fns: FastHashMap<u32, Vec<PathFnEntry>>,
    pub(super) fn_ret_param_flows: FastHashMap<u32, Vec<FnParamRetFlow>>,
    pub(super) pat_flow_binds: Vec<PatFlowBind>,
    pub(super) sink_decl_meta_by_name: FastHashMap<String, usize>,
}

impl TaintBuilder<'_> {
    pub(super) fn collect_struct_decl(
        &mut self,
        name: SymId,
        fields: &[StructField],
        in_cs: bool,
        struct_table: &UnitStructTable<'_>,
        expr_work: &mut Vec<(ExprId, bool)>,
    ) {
        for f in fields {
            if let StructField::Typed {
                name: fname,
                ty,
                default: Some(def_e),
                span,
                ..
            } = f
            {
                let declared =
                    extract_ast_type_taint(self.ast, *ty, self.interner, &mut self.lattice);
                self.intern_struct_field_default_node(name, *fname, *def_e, declared, *span, in_cs);
                self.flows.struct_default_exprs.push((name, *fname, *def_e));
                expr_work.push((*def_e, in_cs));
            }
        }
        let flat = struct_table.expand_fields(name);
        let mut order = Vec::with_capacity(flat.len());
        for ff in flat {
            order.push(ff.name);
            self.flows
                .struct_field_origin
                .insert((name, ff.name), (ff.owner_struct, ff.name));
        }
        self.flows.struct_field_order.insert(name, order);
    }

    /// Resolves local/top-level callable and sink value flows across aliases,
    /// pattern/comprehension binders, struct defaults/constructors, lambdas,
    /// and function/method return expressions to fixed point.
    pub(super) fn resolve_all_sink_and_fn_flows(&mut self) {
        self.flows.sink_decl_meta_by_name.clear();
        self.flows.param_def_owner.clear();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if !meta.is_value_bind
                && !meta.params.is_empty()
                && matches!(meta.key, TaintNodeKey::Def(_))
            {
                self.flows
                    .sink_decl_meta_by_name
                    .entry(meta.name.clone())
                    .or_insert(nid);
            }
            if matches!(meta.key, TaintNodeKey::Def(_) | TaintNodeKey::Lambda(_))
                && !meta.is_value_bind
            {
                for (pidx, p) in meta.params.iter().enumerate() {
                    if let Some(d) = p.def_id {
                        self.flows.param_def_owner.insert(d, (nid as u32, pidx));
                    }
                }
            }
        }
        let raw_binds = self.raw_alias_binds.clone();
        let pat_binds = self.flows.pat_flow_binds.clone();
        let struct_defs = self.flows.struct_default_exprs.clone();
        let fn_bodies: Vec<(u32, ExprId)> = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(nid, m)| match (m.key, m.body) {
                (
                    TaintNodeKey::Def(_) | TaintNodeKey::Lambda(_) | TaintNodeKey::ParamDefault(_),
                    Some(b),
                ) if !m.is_value_bind => Some((nid as u32, b)),
                _ => None,
            })
            .collect();
        loop {
            let mut changed = false;
            for &(s, f, def_expr) in &struct_defs {
                changed |= self.update_struct_default_flows(s, f, def_expr);
            }
            for &(def_id, value, owner_nid) in &raw_binds {
                changed |= self.update_bind_flows(def_id, value, owner_nid);
            }
            for pb in &pat_binds {
                changed |= self.update_pat_bind_flows(pb);
            }
            for &(fn_nid, body) in &fn_bodies {
                changed |= self.update_fn_ret_flows(fn_nid, body);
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
        let flow = self.eval_expr_flow(def_expr);
        let mut changed = false;
        if !flow.sinks.is_empty() {
            changed |= merge_strings(
                self.flows.struct_default_sinks.entry((s, f)).or_default(),
                &flow.sinks,
            );
        }
        if !flow.fns.is_empty() {
            changed |= merge_u32s(
                self.flows.struct_default_fns.entry((s, f)).or_default(),
                &flow.fns,
            );
        }
        if !flow.field_sinks.is_empty() {
            changed |= merge_path_entries(
                self.flows
                    .struct_default_field_sinks
                    .entry((s, f))
                    .or_default(),
                &flow.field_sinks,
            );
        }
        if !flow.field_fns.is_empty() {
            changed |= merge_path_entries(
                self.flows
                    .struct_default_field_fns
                    .entry((s, f))
                    .or_default(),
                &flow.field_fns,
            );
        }
        changed
    }

    fn update_bind_flows(&mut self, def_id: DefId, value: ExprId, owner_nid: Option<u32>) -> bool {
        let flow = self.eval_expr_flow_in(value, owner_nid);
        self.merge_def_flow(def_id, &flow)
    }

    fn update_pat_bind_flows(&mut self, pb: &PatFlowBind) -> bool {
        let src_flow = self.eval_expr_flow_in(pb.src, pb.owner_nid);
        let projected = project_flow_by_path(&src_flow, &pb.path);
        self.merge_def_flow(pb.def_id, &projected)
    }

    fn merge_def_flow(&mut self, def_id: DefId, flow: &ExprFlowVal) -> bool {
        let mut changed =
            merge_nonempty_str(&mut self.flows.local_sink_aliases, def_id, &flow.sinks);
        changed |= merge_nonempty_u32(&mut self.local_fn_aliases, def_id, &flow.fns);
        if !flow.field_sinks.is_empty() {
            changed |= merge_path_entries(
                self.flows.local_field_sinks.entry(def_id).or_default(),
                &flow.field_sinks,
            );
        }
        if !flow.field_fns.is_empty() {
            changed |= merge_path_entries(
                self.flows.local_field_fns.entry(def_id).or_default(),
                &flow.field_fns,
            );
        }
        if !flow.param_refs.is_empty() {
            changed |= merge_unique(
                self.flows.local_param_refs.entry(def_id).or_default(),
                &flow.param_refs,
            );
        }
        if !flow.field_param_refs.is_empty() {
            changed |= merge_path_entries(
                self.flows.local_field_param_refs.entry(def_id).or_default(),
                &flow.field_param_refs,
            );
        }
        changed
    }

    fn update_fn_ret_flows(&mut self, fn_nid: u32, body: ExprId) -> bool {
        let owner_for_eval = match self.nodes[fn_nid as usize].key {
            TaintNodeKey::ParamDefault(_) => self.nodes[fn_nid as usize]
                .params
                .iter()
                .find_map(|p| {
                    p.def_id
                        .and_then(|d| self.flows.param_def_owner.get(&d).copied())
                })
                .map(|(o, _)| o),
            _ => Some(fn_nid),
        };
        let flow = self.eval_expr_flow_in(body, owner_for_eval);
        let mut changed = !flow.sinks.is_empty()
            && merge_strings(
                self.flows.fn_ret_sinks.entry(fn_nid).or_default(),
                &flow.sinks,
            );
        if !flow.fns.is_empty() {
            changed |= merge_u32s(self.flows.fn_ret_fns.entry(fn_nid).or_default(), &flow.fns);
        }
        if !flow.field_sinks.is_empty() {
            changed |= merge_path_entries(
                self.flows.fn_ret_field_sinks.entry(fn_nid).or_default(),
                &flow.field_sinks,
            );
        }
        if !flow.field_fns.is_empty() {
            changed |= merge_path_entries(
                self.flows.fn_ret_field_fns.entry(fn_nid).or_default(),
                &flow.field_fns,
            );
        }
        if let Some(target_owner) = owner_for_eval {
            let pflows = extract_fn_param_ret_flows(target_owner, &flow);
            if !pflows.is_empty() {
                changed |= merge_unique(
                    self.flows.fn_ret_param_flows.entry(fn_nid).or_default(),
                    &pflows,
                );
            }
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

    /// Seeds Phase-1 pattern and comprehension flow bindings from `Match`,
    /// `Else`, and `For` expressions (`C-B6`).
    pub(super) fn collect_pat_flow_binds(&mut self, expr: &Expr, owner_nid: Option<u32>) {
        match expr {
            Expr::Match { scrutinee, arms } => {
                for arm in arms {
                    if !self.effects.is_branch_dead(arm.body) {
                        self.seed_pat_binds_iter(arm.pat, *scrutinee, owner_nid);
                    }
                }
            }
            Expr::Else { expr: base, arms } => {
                for arm in arms {
                    if !self.effects.is_branch_dead(arm.body)
                        && let Some(pat) = arm.pat
                    {
                        self.seed_pat_binds_iter(pat, *base, owner_nid);
                    }
                }
            }
            Expr::For { gens, .. } => {
                for g in gens {
                    for b in &g.binders {
                        if let BindTarget::Name(sym) = b
                            && let Some(&def_id) = self.binder_defs.get(&(*sym, g.span))
                        {
                            self.flows.pat_flow_binds.push(PatFlowBind {
                                def_id,
                                src: g.iter,
                                path: Vec::new(),
                                owner_nid,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn seed_pat_binds_iter(&mut self, root: PatId, src: ExprId, owner_nid: Option<u32>) {
        let mut stack = vec![(root, Vec::new())];
        while let Some((pid, path)) = stack.pop() {
            let span = self.ast.pat_span(pid).unwrap_or_else(Span::synthetic);
            let Some(pat) = self.ast.pat(pid) else {
                continue;
            };
            match pat {
                Pat::Name(sym)
                | Pat::Is {
                    binder: Some(sym), ..
                } => {
                    if let Some(&def_id) = self.binder_defs.get(&(*sym, span)) {
                        self.flows.pat_flow_binds.push(PatFlowBind {
                            def_id,
                            src,
                            path,
                            owner_nid,
                        });
                    }
                }
                Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                    self.push_field_pat_binds(fields, src, &path, owner_nid, &mut stack);
                }
                Pat::Tuple(ps) | Pat::Or(ps) => {
                    for &p in ps {
                        stack.push((p, path.clone()));
                    }
                }
                Pat::List { items, rest } => {
                    for &p in items {
                        stack.push((p, path.clone()));
                    }
                    if let Some(r) = rest {
                        let rs = if items.is_empty() {
                            span
                        } else {
                            Span::new(span.file, span.end, span.end)
                        };
                        if let Some(&def_id) = self.binder_defs.get(&(*r, rs)) {
                            self.flows.pat_flow_binds.push(PatFlowBind {
                                def_id,
                                src,
                                path,
                                owner_nid,
                            });
                        }
                    }
                }
                Pat::Atom {
                    fields, positional, ..
                } => {
                    for &p in positional {
                        stack.push((p, path.clone()));
                    }
                    self.push_field_pat_binds(fields, src, &path, owner_nid, &mut stack);
                }
                _ => {}
            }
        }
    }

    fn push_field_pat_binds(
        &mut self,
        fields: &[zed_syntax::ast::PatField],
        src: ExprId,
        path: &[SymId],
        owner_nid: Option<u32>,
        stack: &mut Vec<(PatId, Vec<SymId>)>,
    ) {
        if path.len() >= MAX_FIELD_PATH_DEPTH {
            return;
        }
        for f in fields {
            let mut sub = path.to_vec();
            sub.push(f.name);
            if let Some(p) = f.pat {
                stack.push((p, sub));
            } else if let Some(&def_id) = self.binder_defs.get(&(f.name, f.span)) {
                self.flows.pat_flow_binds.push(PatFlowBind {
                    def_id,
                    src,
                    path: sub,
                    owner_nid,
                });
            }
        }
    }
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
