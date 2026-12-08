//! Strictly `O(|AST| + V + E)` reverse-dependency worklist fixed-point solver
//! for Phase-1 sink/callable/parameter value flows (`R6-R7-U7`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind};
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, Expr, ExprId};

use crate::effects::is_builtin_or_unresolved_callee;

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_nested::PatFlowBind;
use super::sinks::{SanitizerAuditEntry, TaintViolation};
use super::transfer::{
    TaintVal, extract_secret_subset, is_domain_read_method, is_domain_taint_method,
    is_elem_transform_method, untrusted_id,
};

/// Dynamic dependency trace recorded during a single [`TaintBuilder::eval_expr_flow_in_deps`]
/// call so the Phase-1 worklist wakes only direct consumers of changed entries.
#[derive(Default)]
pub(super) struct FlowReadDeps {
    pub(super) defs: Vec<DefId>,
    pub(super) fns: Vec<u32>,
    pub(super) struct_defaults: Vec<(DeclId, SymId)>,
}

impl FlowReadDeps {
    pub(super) fn clear(&mut self) {
        self.defs.clear();
        self.fns.clear();
        self.struct_defaults.clear();
    }
}

#[derive(Default)]
struct FlowDepGraph {
    def_readers: FastHashMap<DefId, Vec<usize>>,
    def_seen: FastHashSet<(DefId, usize)>,
    fn_readers: FastHashMap<u32, Vec<usize>>,
    fn_seen: FastHashSet<(u32, usize)>,
    struct_readers: FastHashMap<(DeclId, SymId), Vec<usize>>,
    struct_seen: FastHashSet<((DeclId, SymId), usize)>,
}

impl FlowDepGraph {
    fn register(&mut self, item: usize, deps: &FlowReadDeps) {
        for &d in &deps.defs {
            if self.def_seen.insert((d, item)) {
                self.def_readers.entry(d).or_default().push(item);
            }
        }
        for &f in &deps.fns {
            if self.fn_seen.insert((f, item)) {
                self.fn_readers.entry(f).or_default().push(item);
            }
        }
        for &sd in &deps.struct_defaults {
            if self.struct_seen.insert((sd, item)) {
                self.struct_readers.entry(sd).or_default().push(item);
            }
        }
    }

    fn wake_def(&self, d: DefId, in_q: &mut [bool], queue: &mut VecDeque<usize>) {
        if let Some(readers) = self.def_readers.get(&d) {
            wake_list(readers, in_q, queue);
        }
    }

    fn wake_fn(&self, fn_nid: u32, in_q: &mut [bool], queue: &mut VecDeque<usize>) {
        if let Some(readers) = self.fn_readers.get(&fn_nid) {
            wake_list(readers, in_q, queue);
        }
    }

    fn wake_struct(&self, sd: (DeclId, SymId), in_q: &mut [bool], queue: &mut VecDeque<usize>) {
        if let Some(readers) = self.struct_readers.get(&sd) {
            wake_list(readers, in_q, queue);
        }
    }
}

fn wake_list(readers: &[usize], in_q: &mut [bool], queue: &mut VecDeque<usize>) {
    for &r in readers {
        if r < in_q.len() && !in_q[r] {
            in_q[r] = true;
            queue.push_back(r);
        }
    }
}

impl TaintBuilder<'_> {
    /// Resolves local/top-level callable and sink value flows across aliases,
    /// pattern/comprehension binders, struct defaults/constructors, lambdas,
    /// and function/method return expressions in strictly `O(|AST| + V + E)`
    /// via a reverse-dependency worklist (`R6-R7-U7`).
    pub(super) fn resolve_all_sink_and_fn_flows(&mut self) {
        self.init_sink_and_param_owners();
        let struct_defs = self.flows.struct_default_exprs.clone();
        let raw_binds = self.raw_alias_binds.clone();
        let pat_binds: Vec<PatFlowBind> = self.flows.pat_flow_binds.clone();
        let fn_bodies: Vec<(u32, ExprId)> = self.collect_flow_fn_bodies();

        let n_struct = struct_defs.len();
        let n_bind = n_struct + raw_binds.len();
        let n_pat = n_bind + pat_binds.len();
        let total = n_pat + fn_bodies.len();
        if total == 0 {
            return;
        }

        let mut deps_graph = FlowDepGraph::default();
        let mut read_deps = FlowReadDeps::default();
        let mut in_q = vec![true; total];
        let mut queue: VecDeque<usize> = (0..total).collect();

        while let Some(item) = queue.pop_front() {
            in_q[item] = false;
            read_deps.clear();
            if item < n_struct {
                let (decl_id, fname, def_expr, dnid) = struct_defs[item];
                let (sd_changed, fn_changed) = self.update_struct_default_flows(
                    decl_id,
                    fname,
                    def_expr,
                    dnid,
                    &mut read_deps,
                );
                deps_graph.register(item, &read_deps);
                if sd_changed {
                    deps_graph.wake_struct((decl_id, fname), &mut in_q, &mut queue);
                }
                if fn_changed {
                    deps_graph.wake_fn(dnid, &mut in_q, &mut queue);
                }
            } else if item < n_bind {
                let (def_id, value, owner_nid) = raw_binds[item - n_struct];
                let changed = self.update_bind_flows(def_id, value, owner_nid, &mut read_deps);
                deps_graph.register(item, &read_deps);
                if changed {
                    deps_graph.wake_def(def_id, &mut in_q, &mut queue);
                }
            } else if item < n_pat {
                let pb = &pat_binds[item - n_bind];
                let changed = self.update_pat_bind_flows(pb, &mut read_deps);
                deps_graph.register(item, &read_deps);
                if changed {
                    deps_graph.wake_def(pb.def_id, &mut in_q, &mut queue);
                }
            } else {
                let (fn_nid, body) = fn_bodies[item - n_pat];
                let changed = self.update_fn_ret_flows(fn_nid, body, &mut read_deps);
                deps_graph.register(item, &read_deps);
                if changed {
                    deps_graph.wake_fn(fn_nid, &mut in_q, &mut queue);
                }
            }
        }
    }

    fn init_sink_and_param_owners(&mut self) {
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
            if matches!(
                meta.key,
                TaintNodeKey::Def(_)
                    | TaintNodeKey::Lambda(_)
                    | TaintNodeKey::StructFieldDefault(_, _)
            ) && !meta.is_value_bind
            {
                for (pidx, p) in meta.params.iter().enumerate() {
                    if let Some(d) = p.def_id {
                        self.flows.param_def_owner.insert(d, (nid as u32, pidx));
                    }
                }
            }
        }
    }

    /// Resolves `(owner_nid, param_idx)` for parameter `def_id` in lexical context
    /// `cur`, walking `node_parent` first so sibling `StructFieldDefault` nodes sharing
    /// a preceding field's `DefId` resolve to their own node rather than being overwritten.
    pub(super) fn resolve_param_def_owner_in(
        &self,
        def_id: DefId,
        mut cur: Option<u32>,
    ) -> Option<(u32, usize)> {
        while let Some(nid) = cur {
            if let Some(pidx) = self.nodes[nid as usize]
                .params
                .iter()
                .position(|p| p.def_id == Some(def_id))
            {
                return Some((nid, pidx));
            }
            cur = self.node_parent.get(nid as usize).copied().flatten();
        }
        self.flows.param_def_owner.get(&def_id).copied()
    }

    fn collect_flow_fn_bodies(&self) -> Vec<(u32, ExprId)> {
        self.nodes
            .iter()
            .enumerate()
            .filter_map(|(nid, m)| match (m.key, m.body) {
                (
                    TaintNodeKey::Def(_) | TaintNodeKey::Lambda(_) | TaintNodeKey::ParamDefault(_),
                    Some(b),
                ) if !m.is_value_bind => Some((nid as u32, b)),
                _ => None,
            })
            .collect()
    }

    pub(super) fn seed_summary(&self, meta: &CallableMeta) -> TaintSummary {
        let mut val = meta.declared_annot_taint.unwrap_or(TaintSet::CLEAN);
        if meta.is_foreign_source && meta.body.is_none() {
            val = val.join(self.lattice.singleton(untrusted_id()));
        }
        if meta.body.is_none()
            && let Some(rt) = meta.declared_ret_taint
        {
            val = val.join(rt);
        }
        let secret = extract_secret_subset(val, &self.lattice);
        TaintSummary {
            value_taint: if meta.is_sanitizer {
                meta.declared_ret_taint.unwrap_or(TaintSet::CLEAN)
            } else {
                val
            },
            domain_taint: TaintSet::CLEAN,
            secret_taint: secret,
            param_to_return_mask: 0,
            param_sink_mask: 0,
            is_sanitizer: meta.is_sanitizer,
            in_cryptosafe: meta.in_cryptosafe,
            declared_return_taint: meta.declared_ret_taint,
            digest: zed_hash::Digest::ZERO,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unresolved method taint handles domain reads, collection HOFs, and external UFCS HOFs"
    )]
    pub(super) fn eval_unresolved_method_taint(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        receiver: ExprId,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if is_domain_read_method(mname) {
            let arg_join = arg_vals
                .iter()
                .copied()
                .fold(TaintVal::CLEAN, TaintVal::join);
            return TaintVal {
                val: recv_val.domain.join(arg_join.effective()),
                domain: recv_val.domain,
                secret: recv_val.secret.join(arg_join.secret),
                param_mask: recv_val.param_mask | arg_join.param_mask,
                outer: recv_val.outer.join(arg_join.outer),
            };
        }
        if is_domain_taint_method(mname) || is_elem_transform_method(mname) {
            return self.eval_collection_hof(
                call_eid,
                mname,
                recv_val,
                args,
                arg_vals,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations,
            );
        }
        self.check_unresolved_hof_sink_args(
            call_eid,
            Some((receiver, recv_val)),
            args,
            arg_vals,
            summaries,
            expr_vals,
            violations,
        );
        arg_vals.iter().copied().fold(recv_val, TaintVal::join)
    }

    pub(super) fn is_user_run_method(&self, mname: &str, call_eid: ExprId) -> bool {
        mname == "run"
            && self
                .selected_calls
                .and_then(|s| s.get(call_eid.0))
                .is_some_and(|d| {
                    !matches!(
                        self.resolved.defs.get(*d).map(|i| i.kind),
                        Some(DefKind::Prelude { .. })
                    )
                })
    }

    pub(super) fn try_prelude_sanitizer(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        joined_args: TaintVal,
        in_cs: bool,
        record_use: bool,
    ) -> Option<TaintVal> {
        let Some(Expr::Name(sym)) = self.ast.expr(callee) else {
            return None;
        };
        if !is_builtin_or_unresolved_callee(self.resolved, callee) {
            return None;
        }
        let name = self.interner.resolve(*sym)?;
        if !self.config.is_prelude_sanitizer(name) {
            return None;
        }
        if record_use {
            let span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
            self.record_prelude_sanitizer_use(name, span, joined_args.effective());
        }
        let sec = if in_cs && self.config.strict_cryptosafe_secrets {
            joined_args.secret
        } else {
            TaintSet::CLEAN
        };
        Some(TaintVal::from_set(TaintSet::CLEAN, sec))
    }

    pub(super) fn apply_captured_and_lambda_flows(
        &mut self,
        nid: usize,
        call_val: &mut TaintVal,
        mapped_taints: &[TaintSet],
    ) {
        self.apply_captured_outer(nid, call_val);
        if self.record_flows
            && let TaintNodeKey::Lambda(lam_eid) = self.nodes[nid].key
        {
            for (slot, &t) in mapped_taints.iter().enumerate() {
                self.record_lambda_param_taint(lam_eid, slot, t);
            }
        }
    }

    pub(super) fn record_user_sanitizer_use(&mut self, nid: usize, in_taint: TaintSet) {
        if let TaintNodeKey::Def(d) = self.nodes[nid].key
            && let Some(&sidx) = self.sanitizer_by_def.get(&d)
        {
            self.sanitizers[sidx].call_count += 1;
            self.sanitizers[sidx].observed_input_taint =
                self.sanitizers[sidx].observed_input_taint.join(in_taint);
        }
    }

    pub(super) fn collect_arg_vals(
        &mut self,
        call_eid: ExprId,
        args: &[CallArg],
        locals: &FastHashMap<DefId, TaintVal>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> Vec<TaintVal> {
        let mut out = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let tv = if let Some(v) = a.value {
                self.live_val(v, expr_vals)
            } else {
                let res = self
                    .resolved
                    .call_arg_pun_resolution(call_eid, idx)
                    .copied();
                self.lookup_resolution_taint(res.as_ref(), locals)
            };
            out.push(tv);
        }
        out
    }

    pub(super) fn record_prelude_sanitizer_use(
        &mut self,
        name: &str,
        span: Span,
        in_taint: TaintSet,
    ) {
        if let Some(&idx) = self.sanitizer_by_prelude.get(name) {
            self.sanitizers[idx].call_count += 1;
            self.sanitizers[idx].observed_input_taint =
                self.sanitizers[idx].observed_input_taint.join(in_taint);
            return;
        }
        let idx = self.sanitizers.len();
        self.sanitizer_by_prelude.insert(name.to_owned(), idx);
        self.sanitizers.push(SanitizerAuditEntry {
            def_id: None,
            name: name.to_owned(),
            span,
            observed_input_taint: in_taint,
            output_taint: TaintSet::CLEAN,
            call_count: 1,
            is_prelude: true,
        });
    }
}

pub(super) fn join_summary(prev: &TaintSummary, next: &TaintSummary) -> TaintSummary {
    if next.is_sanitizer {
        return *next;
    }
    TaintSummary {
        value_taint: prev.value_taint.join(next.value_taint),
        domain_taint: prev.domain_taint.join(next.domain_taint),
        secret_taint: prev.secret_taint.join(next.secret_taint),
        param_to_return_mask: prev.param_to_return_mask | next.param_to_return_mask,
        param_sink_mask: prev.param_sink_mask | next.param_sink_mask,
        ..*next
    }
}

pub(super) fn summary_changed(prev: &TaintSummary, next: &TaintSummary) -> bool {
    prev.value_taint != next.value_taint
        || prev.domain_taint != next.domain_taint
        || prev.secret_taint != next.secret_taint
        || prev.param_to_return_mask != next.param_to_return_mask
        || prev.param_sink_mask != next.param_sink_mask
}

impl TaintBuilder<'_> {
    pub(super) fn forward_returned_closure_captures(
        &mut self,
        cur_nid: u32,
        callee_nid: u32,
        ret_lams: &[u32],
        slots: &[super::sink_unresolved::MappedArgSlot],
    ) {
        for &lnid in ret_lams {
            let cap = self.node_captured_pmask[lnid as usize];
            let Some(cap_mask) = cap
                .slots
                .iter()
                .flatten()
                .find_map(|&(o, m)| (o == callee_nid).then_some(m))
            else {
                continue;
            };
            let mut next = cap;
            let mut add_pm = 0u64;
            for (p, slot) in slots.iter().enumerate() {
                if (cap_mask >> p.min(63)) & 1 != 0 {
                    add_pm |= slot.val.param_mask;
                    next = next.join(slot.val.outer);
                }
            }
            if add_pm != 0 {
                next = next.add_owner(cur_nid, add_pm);
            }
            if next != cap {
                self.node_captured_pmask[lnid as usize] = next;
                self.dirty_nodes.push(cur_nid as usize);
                self.dirty_nodes.push(lnid as usize);
            }
        }
    }
}
