//! Phase-1 alias resolution, cyclic-SCC exact worklist solver, and monotone
//! closure-capture / lambda-parameter fixed-point convergence (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_ds::{DenseMap, DiGraph, DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::flow_worklist::{join_summary, summary_changed};
use super::lattice::TaintSet;
use super::transfer::TaintVal;

type ClosureWorklist = (Vec<Vec<usize>>, Vec<bool>, VecDeque<usize>);

impl<'a> TaintBuilder<'a> {
    /// Resolves all Phase-1 local/top-level callable and sink value flows to fixed point
    /// BEFORE call-graph edge wiring (`P0-B2`).
    pub(super) fn resolve_collected_aliases(&mut self) {
        self.resolve_all_sink_and_fn_flows();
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
            let prev_ret_pm = self.node_ret_pmask[nid].clone();
            let prev_sink_pm = self.node_sink_pmask[nid].clone();
            let prev_pfc_len = self.node_param_fn_calls[nid].len();
            let prev_opfc_len = self.node_outer_param_fn_calls[nid].len();
            self.ret_env_changed = false;
            let raw = self.compute_node_summary(nid, summaries, scratch_exprs);
            let joined = join_summary(&summaries[nid], &raw);
            if summary_changed(&summaries[nid], &joined)
                || self.node_ret_pmask[nid] != prev_ret_pm
                || self.node_sink_pmask[nid] != prev_sink_pm
                || self.node_param_fn_calls[nid].len() != prev_pfc_len
                || self.node_outer_param_fn_calls[nid].len() != prev_opfc_len
                || self.ret_env_changed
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
    /// Skips in `O(1)` when the unit contains no lambdas or nested callables.
    pub(super) fn converge_closure_and_var_flows(
        &mut self,
        graph: &DiGraph,
        mut summaries: Vec<TaintSummary>,
    ) -> Vec<TaintSummary> {
        let Some((rev, mut in_q, mut queue)) = self.seed_closure_worklist(graph) else {
            return summaries;
        };
        let n = self.nodes.len();
        let mut scratch_exprs = DenseMap::new();
        while let Some(nid) = queue.pop_front() {
            in_q[nid] = false;
            let prev_cap = self.node_captured_pmask[nid].clone();
            let prev_ret_pm = self.node_ret_pmask[nid].clone();
            let prev_sink_pm = self.node_sink_pmask[nid].clone();
            let prev_pfc_len = self.node_param_fn_calls[nid].len();
            let prev_opfc_len = self.node_outer_param_fn_calls[nid].len();
            self.ret_env_changed = false;
            let raw = self.compute_node_summary(nid, &summaries, &mut scratch_exprs);
            let joined = join_summary(&summaries[nid], &raw);
            let cap_changed = self.node_captured_pmask[nid] != prev_cap
                || self.node_ret_pmask[nid] != prev_ret_pm
                || self.node_sink_pmask[nid] != prev_sink_pm
                || self.node_param_fn_calls[nid].len() != prev_pfc_len
                || self.node_outer_param_fn_calls[nid].len() != prev_opfc_len
                || self.ret_env_changed;
            if summary_changed(&summaries[nid], &joined) || cap_changed {
                summaries[nid] = joined;
                for &pred in &rev[nid] {
                    if !in_q[pred] {
                        in_q[pred] = true;
                        queue.push_back(pred);
                    }
                }
                if let Some(parent) = self.node_parent.get(nid).copied().flatten() {
                    let pidx = parent as usize;
                    if pidx < n && !in_q[pidx] {
                        in_q[pidx] = true;
                        queue.push_back(pidx);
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

    fn seed_closure_worklist(&mut self, graph: &DiGraph) -> Option<ClosureWorklist> {
        let nested_nids: Vec<usize> = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(i, m)| {
                (matches!(m.key, TaintNodeKey::Lambda(_))
                    || self.node_parent.get(i).copied().flatten().is_some())
                .then_some(i)
            })
            .collect();
        if nested_nids.is_empty() && self.dirty_nodes.is_empty() {
            return None;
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
        for nid in nested_nids {
            in_q[nid] = true;
            queue.push_back(nid);
        }
        for (nid, m) in self.nodes.iter().enumerate() {
            if matches!(
                m.key,
                TaintNodeKey::ParamDefault(_) | TaintNodeKey::StructFieldDefault(_, _)
            ) && !in_q[nid]
            {
                in_q[nid] = true;
                queue.push_back(nid);
            }
        }
        for dirty in self.dirty_nodes.drain(..) {
            if dirty < n && !in_q[dirty] {
                in_q[dirty] = true;
                queue.push_back(dirty);
            }
        }
        Some((rev, in_q, queue))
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
        let (args, param_offset, recv_expr): (&[CallArg], usize, Option<ExprId>) = match expr {
            Expr::Call { callee, args } => {
                self.resolve_call_nodes(eid, Some(*callee), callees);
                if callees.is_empty() {
                    self.collect_expr_fn_targets(*callee, callees);
                }
                if callees.is_empty() {
                    self.wire_omitted_struct_default_edges(*callee, args, caller, gb);
                }
                (args, 0, None)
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
                self.resolve_method_nodes(eid, *method, callees);
                (args, 1, Some(*receiver))
            }
            Expr::InfixCall { lhs, rhs, .. } => {
                self.resolve_call_nodes(eid, None, callees);
                for &side in &[*lhs, *rhs] {
                    let mut side_fns = Vec::new();
                    self.resolve_call_nodes(side, Some(side), &mut side_fns);
                    self.collect_expr_all_fn_nids(side, &mut side_fns);
                    for c in side_fns {
                        gb.add_edge(caller, DsNodeId(c));
                    }
                }
                (&[], 0, None)
            }
            Expr::Name(_) => {
                if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
                    if let Some(&vnid) = self.value_bind_nodes.get(d) {
                        gb.add_edge(caller, DsNodeId(vnid));
                    } else if let Some(&fnid) = self.node_idx.get(&TaintNodeKey::Def(*d))
                        && fnid != caller.0
                    {
                        gb.add_edge(caller, DsNodeId(fnid));
                    }
                }
                return;
            }
            _ => return,
        };
        for &c in callees.iter() {
            gb.add_edge(caller, DsNodeId(c));
            self.wire_omitted_param_default_edges(c as usize, args, param_offset, caller, gb);
        }
        if let Some(rv) = recv_expr {
            callees.clear();
            self.collect_expr_all_fn_nids(rv, callees);
            callees
                .iter()
                .for_each(|&c| gb.add_edge(caller, DsNodeId(c)));
        }
        self.wire_call_arg_edges(eid, args, caller, gb, callees);
    }

    fn wire_call_arg_edges(
        &self,
        eid: ExprId,
        args: &[CallArg],
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
        callees: &mut Vec<u32>,
    ) {
        for (idx, a) in args.iter().enumerate() {
            callees.clear();
            if let Some(v) = a.value {
                self.resolve_call_nodes(v, Some(v), callees);
                self.collect_expr_all_fn_nids(v, callees);
            } else if let Some(Resolution::Single(d)) =
                self.resolved.call_arg_pun_resolution(eid, idx)
            {
                self.collect_def_fn_targets(*d, callees);
                if let Some(ff) = self.flows.local_field_fns.get(d) {
                    ff.iter()
                        .for_each(|(_, fv)| callees.extend(fv.iter().copied()));
                }
            }
            callees
                .iter()
                .for_each(|&c| gb.add_edge(caller, DsNodeId(c)));
        }
    }

    pub(super) fn record_def_var_taint(&mut self, def_id: DefId, tv: &TaintVal) {
        let prev = self
            .def_var_taint
            .get(&def_id)
            .cloned()
            .unwrap_or(TaintVal::CLEAN);
        let joined = prev.join(tv);
        if joined != prev {
            self.def_var_taint.insert(def_id, joined);
            if let Some(readers) = self.def_readers.get(&def_id) {
                self.dirty_nodes.extend(readers.iter().copied());
            }
        }
    }

    pub(super) fn record_local_capture_flow(&mut self, def_id: DefId, tv: &TaintVal) {
        if !self.record_flows {
            return;
        }
        self.record_def_var_taint(def_id, &tv.strip_param_masks());
        let mut cap = tv.outer.clone();
        if let Some(cur) = self.cur_eval_nid
            && !tv.param_mask.is_empty()
        {
            cap = cap.add_owner(cur, &tv.param_mask);
        }
        self.record_def_outer_capture(def_id, &cap);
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
        if let Some(lv) = locals.get(def_id) {
            return lv.clone();
        }
        if let Some(tv) = self.lookup_default_preceding_taint(*def_id) {
            return tv;
        }
        if let Some(cur) = self.cur_eval_nid
            && self.def_reader_seen.insert((*def_id, cur as usize))
        {
            self.def_readers
                .entry(*def_id)
                .or_default()
                .push(cur as usize);
        }
        let mut tv = self
            .def_var_taint
            .get(def_id)
            .cloned()
            .unwrap_or(TaintVal::CLEAN)
            .strip_param_masks();
        if let Some(cap) = self.def_outer_pmask.get(def_id) {
            let (matched, rem) = cap.split_for_caller(self.cur_eval_nid);
            tv.param_mask.union_assign(&matched);
            if !rem.is_empty() {
                tv.outer = tv.outer.join(&rem);
            }
        }
        tv
    }

    pub(super) fn propagate_primed_sym(
        &self,
        sym: SymId,
        tv: &TaintVal,
        locals: &mut FastHashMap<DefId, TaintVal>,
        local_by_name: &FastHashMap<&'a str, Vec<DefId>>,
    ) {
        let Some(base) = self
            .interner
            .resolve(sym)
            .and_then(|r| r.strip_suffix('\''))
        else {
            return;
        };
        if let Some(defs) = local_by_name.get(base) {
            for &d in defs {
                if let Some(cur) = locals.get_mut(&d) {
                    cur.join_in_place(tv);
                }
            }
        }
    }

    pub(super) fn stmt_block_taint(
        &self,
        sid: StmtId,
        no_tail: bool,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let get = |id: ExprId| self.live_val(id, expr_vals);
        match self.ast.stmt(sid) {
            Some(Stmt::Return(vs)) => {
                let mut acc = TaintVal::CLEAN;
                for &v in vs {
                    acc.join_in_place(&get(v));
                }
                acc
            }
            Some(Stmt::While(c) | Stmt::Until(c)) => {
                let mut cv = get(*c);
                cv.domain = cv.domain.join(cv.val);
                cv
            }
            Some(Stmt::Initial { value, .. }) if no_tail => get(*value),
            Some(Stmt::Bind {
                local,
                targets,
                value,
                ..
            }) if (!*local && no_tail) || self.targets_have_prime(targets) => get(*value),
            Some(Stmt::Push { target, value }) if self.path_has_prime(&target.path) => {
                self.eval_push_target_taint(target, *value, expr_vals)
            }
            Some(Stmt::Expr(e)) => self.eval_expr_stmt_block_taint(*e, expr_vals),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                match self.ast.decl(did) {
                    Some(Decl::Bind {
                        local,
                        targets,
                        value,
                        ..
                    }) if (!*local && no_tail) || self.targets_have_prime(targets) => get(*value),
                    Some(Decl::Push { target, value }) if self.path_has_prime(&target.path) => {
                        self.eval_push_target_taint(target, *value, expr_vals)
                    }
                    Some(Decl::Expr(e)) => self.eval_expr_stmt_block_taint(*e, expr_vals),
                    _ => TaintVal::CLEAN,
                }
            }
            _ => TaintVal::CLEAN,
        }
    }

    fn eval_expr_stmt_block_taint(
        &self,
        e: ExprId,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let (mutates_or_returns, breaks_loop) = self.expr_block_stmt_effect(e);
        if breaks_loop {
            let mut ev = self.live_val(e, expr_vals);
            ev.domain = ev.domain.join(ev.val);
            ev
        } else if mutates_or_returns {
            self.live_val(e, expr_vals)
        } else {
            TaintVal::CLEAN
        }
    }
}
