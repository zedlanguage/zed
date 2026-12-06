//! Phase 2 of ordering/nonblocking/capability analysis: strictly `O(V + E)`
//! live-only Tarjan-SCC propagation of [`NonblockingStatus`] and
//! [`CapabilitySummary`], plus BFS call-chain witness reconstruction.

#![forbid(unsafe_code)]

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, SccResult, tarjan_scc};
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::Capability;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::{ExternalEffects, push_non_block_children, push_stmt_body_exprs};

use super::analyze::{
    CapNodeKey, CapNodeMeta, OrderCapBuilder, build_reverse_adj, reverse_bfs_witness,
    trace_next_hop_chain,
};
use super::capability::{
    CapabilitySummary, CapabilityViolation, direct_expr_capabilities, make_capability_violation,
    push_target_ambient_capability,
};
use super::nonblocking::{
    BlockingReason, NonblockingStatus, NonblockingViolation, direct_expr_blocking,
    expr_declares_nonblocking_port, extract_release_handler_expr, make_nonblocking_violation,
};
use super::{OrderCapSummary, compute_order_cap_digest};

enum ScanWork {
    Expr(ExprId),
    Stmt(StmtId),
    BindLocalPort(StmtId),
    PopScope,
}

impl OrderCapBuilder<'_> {
    pub(super) fn solve_scc_graph(&mut self) -> (DiGraph, SccResult, Vec<OrderCapSummary>) {
        let n = self.nodes.len();
        let mut gb = DiGraphBuilder::with_nodes(n);
        let mut direct_nb: Vec<NonblockingStatus> =
            self.nodes.iter().map(|m| m.direct_nb.clone()).collect();
        let mut direct_caps: Vec<Vec<(Capability, Span)>> =
            self.nodes.iter().map(|m| m.direct_caps.clone()).collect();
        let mut callees = Vec::new();

        for nid in 0..n {
            if let Some(body) = self.nodes[nid].body {
                self.scan_live_body_graph(
                    nid,
                    body,
                    &mut gb,
                    &mut direct_nb[nid],
                    &mut direct_caps[nid],
                    &mut callees,
                );
            }
            let extras = self.nodes[nid].extra_exprs.clone();
            for extra in extras {
                self.scan_live_body_graph(
                    nid,
                    extra,
                    &mut gb,
                    &mut direct_nb[nid],
                    &mut direct_caps[nid],
                    &mut callees,
                );
            }
        }
        self.direct_nb_sites = direct_nb.clone();
        self.direct_cap_sites = direct_caps.clone();

        let graph = gb.build();
        let sccs = tarjan_scc(&graph);
        let mut summaries: Vec<OrderCapSummary> = (0..n)
            .map(|nid| self.initial_summary(nid, &direct_nb[nid], &direct_caps[nid]))
            .collect();

        for comp in &sccs.components {
            let mut joined_nb = NonblockingStatus::Nonblocking;
            let mut joined_caps = CapabilitySummary::default();
            for &u in comp {
                let idx = u.index();
                joined_nb.join_in_place(&summaries[idx].nonblocking);
                joined_caps.join_in_place(&summaries[idx].capabilities);
                for &succ in graph.successors(u) {
                    let sidx = succ.index();
                    joined_nb.join_in_place(&summaries[sidx].nonblocking);
                    joined_caps.join_in_place(&summaries[sidx].capabilities);
                }
            }
            for &u in comp {
                let idx = u.index();
                summaries[idx].nonblocking = joined_nb.clone();
                let mut caps = joined_caps.clone();
                caps.effects |= summaries[idx].effects;
                caps.passed_port_params = self.nodes[idx].passed_port_params.clone();
                caps.refresh_digest();
                summaries[idx].capabilities = caps;
                summaries[idx].digest = compute_order_cap_digest(&summaries[idx]);
            }
        }
        (graph, sccs, summaries)
    }

    fn initial_summary(
        &self,
        nid: usize,
        nb: &NonblockingStatus,
        caps: &[(Capability, Span)],
    ) -> OrderCapSummary {
        let meta = &self.nodes[nid];
        let eff = match meta.key {
            CapNodeKey::Def(d) => self.effects.def_effects(d),
            CapNodeKey::Lambda(e) => self.effects.lambda_effects(e),
            CapNodeKey::TopDecl(_) => ExternalEffects::PURE,
        };
        let mut cap_sum = CapabilitySummary {
            effects: eff,
            required: Vec::new(),
            passed_port_params: meta.passed_port_params.clone(),
            digest: zed_hash::Digest::ZERO,
        };
        for (c, _) in caps {
            cap_sum.insert_required(c.clone());
        }
        cap_sum.refresh_digest();
        let mut out = OrderCapSummary {
            effects: eff,
            order: meta.declared_ret_order.clone(),
            nonblocking: nb.clone(),
            capabilities: cap_sum,
            digest: zed_hash::Digest::ZERO,
        };
        out.digest = compute_order_cap_digest(&out);
        out
    }

    fn scan_live_body_graph(
        &self,
        nid: usize,
        body: ExprId,
        gb: &mut DiGraphBuilder,
        nb: &mut NonblockingStatus,
        caps: &mut Vec<(Capability, Span)>,
        callees: &mut Vec<u32>,
    ) {
        let u = DsNodeId(nid as u32);
        let meta = &self.nodes[nid];
        let mut scopes: Vec<(FastHashSet<SymId>, FastHashSet<SymId>)> = vec![(
            FastHashSet::default(),
            meta.param_names.iter().copied().collect(),
        )];
        let mut stack = vec![ScanWork::Expr(body)];
        let mut kids = Vec::new();
        while let Some(item) = stack.pop() {
            let eid = match item {
                ScanWork::PopScope => {
                    let _ = scopes.pop();
                    continue;
                }
                ScanWork::BindLocalPort(sid) => {
                    if let Some((lnb, lsh)) = scopes.last_mut() {
                        self.record_local_port_bind(sid, lnb, lsh);
                    }
                    continue;
                }
                ScanWork::Stmt(sid) => {
                    stack.push(ScanWork::BindLocalPort(sid));
                    if let Some((lnb, lsh)) = scopes.last() {
                        self.scan_live_stmt_push_caps(sid, meta, lnb, lsh, nb, caps);
                    }
                    kids.clear();
                    push_stmt_body_exprs(self.ast, sid, &mut kids);
                    for &k in kids.iter().rev() {
                        stack.push(ScanWork::Expr(k));
                    }
                    continue;
                }
                ScanWork::Expr(e) => e,
            };
            if self.effects.is_branch_dead(eid) {
                continue;
            }
            self.scan_direct_expr_effects(eid, u, meta, gb, nb, caps, callees);
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            if matches!(expr, Expr::Lambda { .. }) {
                if let Some(&ln) = self.node_idx.get(&CapNodeKey::Lambda(eid)) {
                    gb.add_edge(u, DsNodeId(ln));
                }
                continue;
            }
            self.wire_live_call_edges(eid, expr, u, gb, nb, caps, callees);
            self.push_scan_children(expr, &mut scopes, &mut stack, &mut kids);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "direct expr effect scanner records blocking ops, ambient caps, and release handler edges"
    )]
    fn scan_direct_expr_effects(
        &self,
        eid: ExprId,
        u: DsNodeId,
        meta: &CapNodeMeta,
        gb: &mut DiGraphBuilder,
        nb: &mut NonblockingStatus,
        caps: &mut Vec<(Capability, Span)>,
        callees: &mut Vec<u32>,
    ) {
        nb.join_in_place(&direct_expr_blocking(
            self.ast,
            self.resolved,
            self.effects,
            &self.nonblocking_ports,
            eid,
            self.interner,
        ));
        direct_expr_capabilities(
            self.ast,
            self.resolved,
            &meta.passed_port_defs,
            eid,
            self.interner,
            caps,
        );
        if let Some(rel_expr) = extract_release_handler_expr(self.ast, eid, self.interner) {
            callees.clear();
            self.resolve_call_nodes(rel_expr, Some(rel_expr), callees);
            for &c in callees.iter() {
                gb.add_edge(u, DsNodeId(c));
            }
        }
    }

    fn push_scan_children(
        &self,
        expr: &Expr,
        scopes: &mut Vec<(FastHashSet<SymId>, FastHashSet<SymId>)>,
        stack: &mut Vec<ScanWork>,
        kids: &mut Vec<ExprId>,
    ) {
        if let Expr::Block { stmts, tail } = expr {
            let inherited = scopes.last().cloned().unwrap_or_default();
            scopes.push(inherited);
            stack.push(ScanWork::PopScope);
            if let Some(t) = tail {
                stack.push(ScanWork::Expr(*t));
            }
            for &sid in stmts.iter().rev() {
                stack.push(ScanWork::Stmt(sid));
            }
        } else {
            kids.clear();
            push_non_block_children(expr, kids);
            for &k in kids.iter().rev() {
                stack.push(ScanWork::Expr(k));
            }
        }
    }

    fn record_local_port_bind(
        &self,
        sid: StmtId,
        local_nb: &mut FastHashSet<SymId>,
        local_shadowed: &mut FastHashSet<SymId>,
    ) {
        let (targets, value) = match self.ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => (targets.as_slice(), *value),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                match self.ast.decl(did) {
                    Some(Decl::Bind { targets, value, .. }) => (targets.as_slice(), *value),
                    _ => return,
                }
            }
            _ => return,
        };
        let is_nb = expr_declares_nonblocking_port(self.ast, value, self.interner);
        for t in targets {
            if let BindTarget::Name(sym) = t {
                local_shadowed.insert(*sym);
                if is_nb {
                    local_nb.insert(*sym);
                } else {
                    local_nb.remove(sym);
                }
            }
        }
    }

    fn scan_live_stmt_push_caps(
        &self,
        sid: StmtId,
        meta: &CapNodeMeta,
        local_nb: &FastHashSet<SymId>,
        local_shadowed: &FastHashSet<SymId>,
        nb: &mut NonblockingStatus,
        caps: &mut Vec<(Capability, Span)>,
    ) {
        let sp = self.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        let target = match self.ast.stmt(sid) {
            Some(Stmt::Push { target, .. }) => Some(target),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                match self.ast.decl(did) {
                    Some(Decl::Push { target, .. }) => Some(target),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(tgt) = target else {
            return;
        };
        let is_primed = tgt.port.is_none()
            && tgt.path.len() == 1
            && tgt
                .path
                .first()
                .and_then(|&s| self.interner.resolve(s))
                .is_some_and(|n| n.ends_with('\''));
        if is_primed {
            return;
        }
        let target_is_nb = tgt.path.len() == 1
            && tgt.port.is_none()
            && tgt.path.first().is_some_and(|sym| {
                local_nb.contains(sym)
                    || (!local_shadowed.contains(sym) && self.top_nb_port_names.contains(sym))
            });
        if !target_is_nb {
            let pname = tgt
                .port
                .or_else(|| tgt.path.last().copied())
                .and_then(|s| self.interner.resolve(s))
                .unwrap_or("port");
            nb.join_in_place(&NonblockingStatus::Blocking {
                reason: BlockingReason::BlockingPortOp(pname.to_owned()),
                span: sp,
            });
        }
        if let Some(cap) =
            push_target_ambient_capability(tgt, &meta.passed_port_names, self.interner)
        {
            caps.push((cap, sp));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "call-edge wirer resolves direct/aliased callees, aliased builtins, and HOF/callback args"
    )]
    fn wire_live_call_edges(
        &self,
        eid: ExprId,
        expr: &Expr,
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
        nb: &mut NonblockingStatus,
        caps: &mut Vec<(Capability, Span)>,
        callees: &mut Vec<u32>,
    ) {
        let span = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let args = match expr {
            Expr::Call { callee, args } => {
                callees.clear();
                self.resolve_call_nodes(eid, Some(*callee), callees);
                self.record_aliased_builtin_effects(*callee, span, nb, caps);
                args.as_slice()
            }
            Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
                callees.clear();
                self.resolve_method_nodes(eid, *method, callees);
                args.as_slice()
            }
            Expr::InfixCall { .. } => {
                callees.clear();
                self.resolve_call_nodes(eid, None, callees);
                &[]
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
                self.record_aliased_builtin_effects(v, a.span, nb, caps);
            }
        }
    }

    pub(super) fn check_nonblocking_contracts(
        &self,
        graph: &DiGraph,
        summaries: &[OrderCapSummary],
    ) -> Vec<NonblockingViolation> {
        let mut violating = Vec::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if !meta.declared_nonblocking || meta.body.is_none() {
                continue;
            }
            let status = &summaries[nid].nonblocking;
            if status.is_blocking() || (self.config.strict_nonblocking && status.is_assumed()) {
                violating.push(nid);
            }
        }
        if violating.is_empty() {
            return Vec::new();
        }
        let rev = build_reverse_adj(graph, self.nodes.len());
        let (next_hop, _) = reverse_bfs_witness(&rev, self.nodes.len(), |k| {
            if self.direct_nb_sites[k].is_blocking()
                || (self.config.strict_nonblocking && self.direct_nb_sites[k].is_assumed())
            {
                Some(self.nodes[k].span)
            } else {
                None
            }
        });
        violating
            .into_iter()
            .map(|nid| {
                let meta = &self.nodes[nid];
                let chain = trace_next_hop_chain(nid, &next_hop, &self.nodes);
                make_nonblocking_violation(
                    &meta.name,
                    meta.span,
                    chain,
                    summaries[nid].nonblocking.clone(),
                )
            })
            .collect()
    }

    pub(super) fn check_capability_policy(
        &self,
        graph: &DiGraph,
        summaries: &[OrderCapSummary],
    ) -> Vec<CapabilityViolation> {
        if !self.config.capability_policy.enforce {
            return Vec::new();
        }
        let mut denied_by_cap: std::collections::BTreeMap<Capability, Vec<usize>> =
            std::collections::BTreeMap::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if matches!(meta.key, CapNodeKey::Lambda(_)) {
                continue;
            }
            for cap in &summaries[nid].capabilities.required {
                if !self.config.capability_policy.allows(cap) {
                    denied_by_cap.entry(cap.clone()).or_default().push(nid);
                }
            }
        }
        if denied_by_cap.is_empty() {
            return Vec::new();
        }
        let rev = build_reverse_adj(graph, self.nodes.len());
        let mut out = Vec::new();
        for (cap, callers) in denied_by_cap {
            let (next_hop, site_spans) = reverse_bfs_witness(&rev, self.nodes.len(), |k| {
                self.direct_cap_sites[k]
                    .iter()
                    .find(|(c, _)| *c == cap)
                    .map(|(_, sp)| *sp)
            });
            for nid in callers {
                let meta = &self.nodes[nid];
                let chain = trace_next_hop_chain(nid, &next_hop, &self.nodes);
                let site_span = site_spans[nid].unwrap_or(meta.span);
                out.push(make_capability_violation(
                    &meta.name,
                    cap.clone(),
                    chain,
                    site_span,
                    &self.config.capability_policy,
                ));
            }
        }
        out
    }
}
