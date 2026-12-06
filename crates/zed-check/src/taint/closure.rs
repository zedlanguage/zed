//! Phase-1 alias resolution, cyclic-SCC exact worklist solver, and monotone
//! closure-capture / lambda-parameter fixed-point convergence (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::{DenseMap, DiGraph, DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::lattice::TaintSet;
use super::sink_val::expr_may_name_direct_sink;
use super::transfer::TaintVal;

impl TaintBuilder<'_> {
    /// Resolves all Phase-1 local/top-level callable and sink alias chains to fixed point
    /// BEFORE call-graph edge wiring (`P0-B2`).
    pub(super) fn resolve_collected_aliases(&mut self) {
        let raw = self.raw_alias_binds.clone();
        loop {
            let mut changed = false;
            for &(def_id, value) in &raw {
                changed |= self.try_resolve_single_alias(def_id, value);
            }
            if !changed {
                break;
            }
        }
    }

    fn try_resolve_single_alias(
        &mut self,
        def_id: zed_resolve::DefId,
        value: zed_syntax::ast::ExprId,
    ) -> bool {
        let Some(expr) = self.ast.expr(value) else {
            return false;
        };
        match expr {
            Expr::Lambda { .. } => {
                if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(value)) {
                    return insert_fn_alias(&mut self.local_fn_aliases, def_id, &[lnid]);
                }
            }
            Expr::Name(sym) => {
                let mut changed = false;
                if let Some(Resolution::Single(target_def)) = self.resolved.expr_resolution(value) {
                    if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(*target_def))
                        && !self.nodes[nid as usize].is_value_bind
                    {
                        changed |= insert_fn_alias(&mut self.local_fn_aliases, def_id, &[nid]);
                    } else if let Some(aliased) = self.local_fn_aliases.get(target_def).cloned() {
                        changed |= insert_fn_alias(&mut self.local_fn_aliases, def_id, &aliased);
                    }
                    if let Some(sink_name) = self.local_sink_aliases.get(target_def).cloned() {
                        changed |=
                            insert_sink_alias(&mut self.local_sink_aliases, def_id, sink_name);
                    }
                }
                if expr_may_name_direct_sink(self.resolved, value)
                    && let Some(name) = self.interner.resolve(*sym)
                    && self.config.find_sink(name, false).is_some()
                {
                    changed |=
                        insert_sink_alias(&mut self.local_sink_aliases, def_id, name.to_owned());
                }
                return changed;
            }
            _ => {}
        }
        false
    }

    /// Exact monotone worklist solver for a cyclic SCC (zero arbitrary iteration cutoff, `P0-2E`).
    pub(super) fn solve_cyclic_scc(
        &mut self,
        comp: &[DsNodeId],
        graph: &DiGraph,
        summaries: &mut [TaintSummary],
        scratch_exprs: &mut DenseMap<u32, TaintVal>,
    ) {
        let mut comp_pos: FastHashMap<usize, usize> = FastHashMap::default();
        for (i, &u) in comp.iter().enumerate() {
            comp_pos.insert(u.index(), i);
        }
        let mut rev_in_comp: Vec<Vec<usize>> = vec![Vec::new(); comp.len()];
        for (i, &u) in comp.iter().enumerate() {
            for &succ in graph.successors(u) {
                if let Some(&j) = comp_pos.get(&succ.index()) {
                    rev_in_comp[j].push(i);
                }
            }
        }
        let mut in_q = vec![true; comp.len()];
        let mut queue: VecDeque<usize> = (0..comp.len()).collect();
        while let Some(pos) = queue.pop_front() {
            in_q[pos] = false;
            let nid = comp[pos].index();
            let prev_pfc_len = self.node_param_fn_calls[nid].len();
            let raw = self.compute_node_summary(nid, summaries, scratch_exprs);
            let joined = join_summary(&summaries[nid], &raw);
            if summary_changed(&summaries[nid], &joined)
                || self.node_param_fn_calls[nid].len() != prev_pfc_len
            {
                summaries[nid] = joined;
                for &pred_pos in &rev_in_comp[pos] {
                    if !in_q[pred_pos] {
                        in_q[pred_pos] = true;
                        queue.push_back(pred_pos);
                    }
                }
            }
        }
    }

    /// Monotone closure-capture and lambda-to-lambda parameter flow worklist (`P0-A`, `P0-B1`).
    /// Skips in `O(1)` when the unit contains no lambdas.
    pub(super) fn converge_closure_and_var_flows(
        &mut self,
        graph: &DiGraph,
        mut summaries: Vec<TaintSummary>,
    ) -> Vec<TaintSummary> {
        let lambda_nids: Vec<usize> = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, m)| matches!(m.key, TaintNodeKey::Lambda(_)).then_some(i))
            .collect();
        if lambda_nids.is_empty() {
            return summaries;
        }
        let n = self.nodes.len();
        let mut rev = vec![Vec::new(); n];
        for u in 0..n {
            for &succ in graph.successors(DsNodeId(u as u32)) {
                rev[succ.index()].push(u);
            }
        }
        let mut in_q = vec![false; n];
        let mut queue = VecDeque::new();
        for nid in lambda_nids {
            in_q[nid] = true;
            queue.push_back(nid);
        }
        self.dirty_nodes.clear();
        let mut scratch_exprs = DenseMap::new();
        while let Some(nid) = queue.pop_front() {
            in_q[nid] = false;
            let prev_cap = self.node_captured_pmask[nid];
            let prev_pfc_len = self.node_param_fn_calls[nid].len();
            let raw = self.compute_node_summary(nid, &summaries, &mut scratch_exprs);
            let joined = join_summary(&summaries[nid], &raw);
            let cap_changed = self.node_captured_pmask[nid] != prev_cap
                || self.node_param_fn_calls[nid].len() != prev_pfc_len;
            if summary_changed(&summaries[nid], &joined) || cap_changed {
                summaries[nid] = joined;
                for &pred in &rev[nid] {
                    if !in_q[pred] {
                        in_q[pred] = true;
                        queue.push_back(pred);
                    }
                }
            }
            for dirty in self.dirty_nodes.drain(..) {
                if dirty < n && !in_q[dirty] {
                    in_q[dirty] = true;
                    queue.push_back(dirty);
                }
            }
        }
        summaries
    }

    pub(super) fn add_live_call_edges(
        &self,
        body: ExprId,
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
        callees: &mut Vec<u32>,
    ) {
        let mut stack = vec![body];
        let mut kids = Vec::new();
        while let Some(eid) = stack.pop() {
            if self.effects.is_branch_dead(eid) {
                continue;
            }
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            if matches!(expr, Expr::Lambda { .. }) {
                if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(eid)) {
                    gb.add_edge(caller, DsNodeId(lnid));
                }
                continue;
            }
            self.wire_expr_call_edges(eid, expr, caller, gb, callees);
            if let Expr::Block { stmts, tail } = expr {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    push_stmt_body_exprs(self.ast, sid, &mut stack);
                }
            } else {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                stack.extend(kids.iter().copied());
            }
        }
    }

    fn wire_expr_call_edges(
        &self,
        eid: ExprId,
        expr: &Expr,
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
        callees: &mut Vec<u32>,
    ) {
        callees.clear();
        let args: &[zed_syntax::ast::CallArg] = match expr {
            Expr::Call { callee, args } => {
                self.resolve_call_nodes(eid, Some(*callee), callees);
                args
            }
            Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
                self.resolve_method_nodes(eid, *method, callees);
                args
            }
            Expr::InfixCall { .. } => {
                self.resolve_call_nodes(eid, None, callees);
                &[]
            }
            Expr::Name(_) => {
                if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid)
                    && let Some(&vnid) = self.value_bind_nodes.get(d)
                {
                    gb.add_edge(caller, DsNodeId(vnid));
                }
                return;
            }
            _ => return,
        };
        for &c in callees.iter() {
            gb.add_edge(caller, DsNodeId(c));
        }
        for a in args {
            if let Some(v) = a.value {
                callees.clear();
                self.resolve_call_nodes(v, Some(v), callees);
                for &c in callees.iter() {
                    gb.add_edge(caller, DsNodeId(c));
                }
            }
        }
    }

    pub(super) fn record_alias_binding(&mut self, binder_def: DefId, value: ExprId) {
        let _ = self.try_resolve_single_alias(binder_def, value);
    }

    pub(super) fn lookup_sink_for_callee(&self, callee: ExprId, is_method: bool) -> Option<String> {
        if let Some(Expr::Name(sym)) = self.ast.expr(callee) {
            if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(callee)
                && let Some(alias) = self.local_sink_aliases.get(d)
            {
                return Some(alias.clone());
            }
            if expr_may_name_direct_sink(self.resolved, callee)
                && let Some(name) = self.interner.resolve(*sym)
                && self.config.find_sink(name, is_method).is_some()
            {
                return Some(name.to_owned());
            }
        }
        None
    }

    pub(super) fn record_def_var_taint(&mut self, def_id: DefId, tv: TaintVal) {
        let prev = self
            .def_var_taint
            .get(&def_id)
            .copied()
            .unwrap_or(TaintVal::CLEAN);
        let joined = prev.join(tv);
        if joined != prev {
            self.def_var_taint.insert(def_id, joined);
            if let Some(readers) = self.def_readers.get(&def_id) {
                self.dirty_nodes.extend(readers.iter().copied());
            }
        }
    }

    pub(super) fn record_local_capture_flow(&mut self, def_id: DefId, tv: TaintVal) {
        if !self.record_flows {
            return;
        }
        self.record_def_var_taint(def_id, tv.strip_param_masks());
        if let Some(cur) = self.cur_eval_nid {
            if tv.param_mask != 0 {
                self.def_outer_pmask
                    .entry(def_id)
                    .and_modify(|(o, m)| {
                        if *o == cur {
                            *m |= tv.param_mask;
                        }
                    })
                    .or_insert((cur, tv.param_mask));
            } else if let Some(o) = tv.outer_owner
                && tv.outer_pmask != 0
            {
                self.def_outer_pmask
                    .entry(def_id)
                    .and_modify(|(eo, m)| {
                        if *eo == o {
                            *m |= tv.outer_pmask;
                        }
                    })
                    .or_insert((o, tv.outer_pmask));
            }
        }
    }

    pub(super) fn record_lambda_param_taint(&mut self, lam_eid: ExprId, slot: usize, t: TaintSet) {
        if t.is_clean() {
            return;
        }
        let prev = self
            .lambda_param_taint
            .get(&(lam_eid, slot))
            .copied()
            .unwrap_or(TaintSet::CLEAN);
        let joined = prev.join(t);
        if joined != prev {
            self.lambda_param_taint.insert((lam_eid, slot), joined);
            if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(lam_eid)) {
                self.dirty_nodes.push(lnid as usize);
            }
        }
    }

    pub(super) fn lookup_resolution_taint(
        &mut self,
        res: Option<&Resolution>,
        locals: &FastHashMap<DefId, TaintVal>,
    ) -> TaintVal {
        let Some(Resolution::Single(def_id)) = res else {
            return TaintVal::CLEAN;
        };
        if let Some(&lv) = locals.get(def_id) {
            return lv;
        }
        if let Some(cur) = self.cur_eval_nid {
            let readers = self.def_readers.entry(*def_id).or_default();
            if !readers.contains(&(cur as usize)) {
                readers.push(cur as usize);
            }
        }
        let mut tv = self
            .def_var_taint
            .get(def_id)
            .copied()
            .unwrap_or(TaintVal::CLEAN)
            .strip_param_masks();
        if let Some(&(owner, mask)) = self.def_outer_pmask.get(def_id)
            && self.cur_eval_nid != Some(owner)
        {
            tv.outer_owner = Some(owner);
            tv.outer_pmask = mask;
        }
        tv
    }

    pub(super) fn propagate_primed_sym(
        &self,
        sym: SymId,
        tv: TaintVal,
        locals: &mut FastHashMap<DefId, TaintVal>,
    ) {
        let Some(raw) = self.interner.resolve(sym) else {
            return;
        };
        let Some(base) = raw.strip_suffix('\'') else {
            return;
        };
        for (&d, cur) in locals.iter_mut() {
            if self
                .resolved
                .def(d)
                .and_then(|info| self.interner.resolve(info.name))
                == Some(base)
            {
                *cur = cur.join(tv);
            }
        }
    }
}

fn insert_fn_alias(
    map: &mut FastHashMap<zed_resolve::DefId, Vec<u32>>,
    def_id: zed_resolve::DefId,
    targets: &[u32],
) -> bool {
    let entry = map.entry(def_id).or_default();
    let mut changed = false;
    for &t in targets {
        if !entry.contains(&t) {
            entry.push(t);
            changed = true;
        }
    }
    changed
}

fn insert_sink_alias(
    map: &mut FastHashMap<zed_resolve::DefId, String>,
    def_id: zed_resolve::DefId,
    sink_name: String,
) -> bool {
    if map.get(&def_id).is_some_and(|cur| cur == &sink_name) {
        return false;
    }
    map.insert(def_id, sink_name);
    true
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
