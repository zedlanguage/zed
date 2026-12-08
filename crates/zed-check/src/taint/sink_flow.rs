//! Fixed-point flow resolution for sink-valued and callable-valued expressions
//! across conditionals, matches, comprehensions, blocks, nested structs/imports,
//! `with` updates, lambdas, methods, and struct-parameter field paths (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, DeclId, Expr, ExprId, Pat, PatId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::flow_worklist::FlowReadDeps;
use super::lattice::TaintSet;
use super::param_flow::{
    FnParamRetFlow, ParamFlowRef, PathParamMap, attach_param_refs_under_path,
    extract_fn_param_ret_flows,
};
use super::path_map::{IndexedPathMap, project_flow_by_path};
use super::sink_nested::{ExprFlowVal, MAX_FIELD_PATH_DEPTH, PatFlowBind, PathFnMap, PathSinkMap};
use super::sinks::TaintViolation;
use super::transfer::TaintVal;
use super::{merge_strings, merge_u32s, merge_unique};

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
        self.field_sinks.merge_entries(&other.field_sinks);
        self.field_fns.merge_entries(&other.field_fns);
        merge_unique(&mut self.param_refs, &other.param_refs);
        self.field_param_refs.merge_entries(&other.field_param_refs);
    }

    pub(super) fn attach_under_path(&mut self, prefix: &[SymId], child: &Self) {
        if prefix.is_empty() || prefix.len() > MAX_FIELD_PATH_DEPTH {
            return;
        }
        if !child.sinks.is_empty() {
            self.field_sinks.merge_one(prefix, &child.sinks);
        }
        if !child.fns.is_empty() {
            self.field_fns.merge_one(prefix, &child.fns);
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
    dst: &mut IndexedPathMap<T>,
    prefix: &[SymId],
    src: &IndexedPathMap<T>,
) {
    for (sub, vals) in src.iter() {
        if prefix.len() + sub.len() <= MAX_FIELD_PATH_DEPTH {
            let mut full = Vec::with_capacity(prefix.len() + sub.len());
            full.extend_from_slice(prefix);
            full.extend_from_slice(sub);
            dst.merge_one(&full, vals);
        }
    }
}

/// Compact container for Phase-1 sink/callable value-flow tables keyed by
/// canonical struct `DeclId` (`R6-R7-U2`) and `O(1)` [`IndexedPathMap`] (`R6-R7-U7`).
#[derive(Default)]
pub(super) struct SinkFlowState {
    pub(super) local_sink_aliases: FastHashMap<DefId, Vec<String>>,
    pub(super) struct_decl_by_def: FastHashMap<DefId, DeclId>,
    pub(super) struct_decl_by_unique_sym: FastHashMap<SymId, Option<DeclId>>,
    pub(super) struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_field_origin: FastHashMap<(DeclId, SymId), (DeclId, SymId)>,
    pub(super) struct_default_nodes: FastHashMap<(DeclId, SymId), u32>,
    pub(super) struct_default_exprs: Vec<(DeclId, SymId, ExprId, u32)>,
    pub(super) struct_default_sinks: FastHashMap<(DeclId, SymId), Vec<String>>,
    pub(super) struct_default_fns: FastHashMap<(DeclId, SymId), Vec<u32>>,
    pub(super) struct_default_field_sinks: FastHashMap<(DeclId, SymId), PathSinkMap>,
    pub(super) struct_default_field_fns: FastHashMap<(DeclId, SymId), PathFnMap>,
    pub(super) local_field_sinks: FastHashMap<DefId, PathSinkMap>,
    pub(super) local_field_fns: FastHashMap<DefId, PathFnMap>,
    pub(super) param_def_owner: FastHashMap<DefId, (u32, usize)>,
    pub(super) local_param_refs: FastHashMap<DefId, Vec<ParamFlowRef>>,
    pub(super) local_field_param_refs: FastHashMap<DefId, PathParamMap>,
    pub(super) fn_ret_sinks: FastHashMap<u32, Vec<String>>,
    pub(super) fn_ret_fns: FastHashMap<u32, Vec<u32>>,
    pub(super) fn_ret_field_sinks: FastHashMap<u32, PathSinkMap>,
    pub(super) fn_ret_field_fns: FastHashMap<u32, PathFnMap>,
    pub(super) fn_ret_param_flows: FastHashMap<u32, Vec<FnParamRetFlow>>,
    pub(super) pat_flow_binds: Vec<PatFlowBind>,
    pub(super) sink_decl_meta_by_name: FastHashMap<String, usize>,
}

impl TaintBuilder<'_> {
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

    pub(super) fn update_struct_default_flows(
        &mut self,
        decl_id: DeclId,
        f: SymId,
        def_expr: ExprId,
        dnid: u32,
        read_deps: &mut FlowReadDeps,
    ) -> (bool, bool) {
        let flow = self.eval_expr_flow_in_deps(def_expr, Some(dnid), Some(read_deps));
        let mut sd_changed = false;
        if !flow.sinks.is_empty() {
            sd_changed |= merge_strings(
                self.flows
                    .struct_default_sinks
                    .entry((decl_id, f))
                    .or_default(),
                &flow.sinks,
            );
        }
        if !flow.fns.is_empty() {
            sd_changed |= merge_u32s(
                self.flows
                    .struct_default_fns
                    .entry((decl_id, f))
                    .or_default(),
                &flow.fns,
            );
        }
        if !flow.field_sinks.is_empty() {
            sd_changed |= self
                .flows
                .struct_default_field_sinks
                .entry((decl_id, f))
                .or_default()
                .merge_entries(&flow.field_sinks);
        }
        if !flow.field_fns.is_empty() {
            sd_changed |= self
                .flows
                .struct_default_field_fns
                .entry((decl_id, f))
                .or_default()
                .merge_entries(&flow.field_fns);
        }
        let pflows = extract_fn_param_ret_flows(dnid, &flow);
        let fn_changed = !pflows.is_empty()
            && merge_unique(
                self.flows.fn_ret_param_flows.entry(dnid).or_default(),
                &pflows,
            );
        (sd_changed, fn_changed)
    }

    pub(super) fn update_bind_flows(
        &mut self,
        def_id: DefId,
        value: ExprId,
        owner_nid: Option<u32>,
        read_deps: &mut FlowReadDeps,
    ) -> bool {
        let flow = self.eval_expr_flow_in_deps(value, owner_nid, Some(read_deps));
        self.merge_def_flow(def_id, &flow)
    }

    pub(super) fn update_pat_bind_flows(
        &mut self,
        pb: &PatFlowBind,
        read_deps: &mut FlowReadDeps,
    ) -> bool {
        let src_flow = self.eval_expr_flow_in_deps(pb.src, pb.owner_nid, Some(read_deps));
        let projected = project_flow_by_path(&src_flow, &pb.path);
        self.merge_def_flow(pb.def_id, &projected)
    }

    fn merge_def_flow(&mut self, def_id: DefId, flow: &ExprFlowVal) -> bool {
        let mut changed =
            merge_nonempty_str(&mut self.flows.local_sink_aliases, def_id, &flow.sinks);
        changed |= merge_nonempty_u32(&mut self.local_fn_aliases, def_id, &flow.fns);
        if !flow.field_sinks.is_empty() {
            changed |= self
                .flows
                .local_field_sinks
                .entry(def_id)
                .or_default()
                .merge_entries(&flow.field_sinks);
        }
        if !flow.field_fns.is_empty() {
            changed |= self
                .flows
                .local_field_fns
                .entry(def_id)
                .or_default()
                .merge_entries(&flow.field_fns);
        }
        if !flow.param_refs.is_empty() {
            changed |= merge_unique(
                self.flows.local_param_refs.entry(def_id).or_default(),
                &flow.param_refs,
            );
        }
        if !flow.field_param_refs.is_empty() {
            changed |= self
                .flows
                .local_field_param_refs
                .entry(def_id)
                .or_default()
                .merge_entries(&flow.field_param_refs);
        }
        changed
    }

    pub(super) fn update_fn_ret_flows(
        &mut self,
        fn_nid: u32,
        body: ExprId,
        read_deps: &mut FlowReadDeps,
    ) -> bool {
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
        let flow = self.eval_expr_flow_in_deps(body, owner_for_eval, Some(read_deps));
        let mut changed = !flow.sinks.is_empty()
            && merge_strings(
                self.flows.fn_ret_sinks.entry(fn_nid).or_default(),
                &flow.sinks,
            );
        if !flow.fns.is_empty() {
            changed |= merge_u32s(self.flows.fn_ret_fns.entry(fn_nid).or_default(), &flow.fns);
        }
        if !flow.field_sinks.is_empty() {
            changed |= self
                .flows
                .fn_ret_field_sinks
                .entry(fn_nid)
                .or_default()
                .merge_entries(&flow.field_sinks);
        }
        if !flow.field_fns.is_empty() {
            changed |= self
                .flows
                .fn_ret_field_fns
                .entry(fn_nid)
                .or_default()
                .merge_entries(&flow.field_fns);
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

    #[expect(
        clippy::too_many_arguments,
        reason = "infix sink/sanitizer pre-check validates declared sinks and prelude sanitizers"
    )]
    pub(super) fn check_infix_sink_or_sanitizer(
        &mut self,
        eid: ExprId,
        op: SymId,
        synth_args: &[CallArg; 2],
        arg_vals: &[TaintVal; 2],
        call_sp: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> Option<TaintVal> {
        let name = self.interner.resolve(op)?;
        if let Some(sink) = self.config.find_sink(name, false).cloned() {
            let decl_nid = self.find_sink_decl_nid_by_name(name);
            self.check_sink_call(
                &sink, decl_nid, synth_args, arg_vals, false, call_sp, summaries, expr_vals,
                violations,
            );
            return None;
        }
        if is_builtin_or_unresolved_callee(self.resolved, eid)
            && self.config.is_prelude_sanitizer(name)
        {
            let joined = arg_vals[0].join(arg_vals[1]);
            if violations.is_some() {
                self.record_prelude_sanitizer_use(name, call_sp, joined.effective());
            }
            let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                joined.secret
            } else {
                TaintSet::CLEAN
            };
            return Some(TaintVal::from_set(TaintSet::CLEAN, sec));
        }
        None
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
