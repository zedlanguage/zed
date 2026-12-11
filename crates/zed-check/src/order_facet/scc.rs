//! Phase 2 of ordering/nonblocking/capability analysis: strictly `O(V + E)`
//! live-only Tarjan-SCC propagation of [`NonblockingStatus`] and
//! [`CapabilitySummary`], plus BFS call-chain witness reconstruction.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, SccResult, tarjan_scc};
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::{Capability, DefKind};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, Stmt, StmtId};

use crate::effects::{ExternalEffects, push_non_block_children, push_stmt_body_exprs};

use super::analyze::{CapNodeKey, CapNodeMeta, OrderCapBuilder};
use super::capability::{
    CapabilitySummary, direct_expr_capabilities, push_target_ambient_capability,
};
use super::nonblocking::{
    BlockingReason, NonblockingStatus, direct_expr_blocking, expr_declares_nonblocking_port,
    extract_release_handler_expr,
};
use super::{OrderCapSummary, compute_order_cap_digest};

enum ScanWork {
    Expr(ExprId),
    Stmt(StmtId),
    BindLocalPort(StmtId),
    PopScope(usize),
}

/// Undo-logged local port scope replacing `O(D^2)` `FastHashSet` cloning on nested blocks.
struct PortScopeState {
    local_nb: FastHashSet<SymId>,
    local_shadowed: FastHashSet<SymId>,
    undo: Vec<(SymId, bool, bool)>,
}

impl PortScopeState {
    fn new(params: &[SymId]) -> Self {
        Self {
            local_nb: FastHashSet::default(),
            local_shadowed: params.iter().copied().collect(),
            undo: Vec::new(),
        }
    }

    fn bind(&mut self, sym: SymId, is_nb: bool) {
        let was_nb = self.local_nb.contains(&sym);
        let was_sh = self.local_shadowed.contains(&sym);
        self.undo.push((sym, was_nb, was_sh));
        self.local_shadowed.insert(sym);
        if is_nb {
            self.local_nb.insert(sym);
        } else {
            self.local_nb.remove(&sym);
        }
    }

    fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let Some((sym, was_nb, was_sh)) = self.undo.pop() else {
                break;
            };
            if was_nb {
                self.local_nb.insert(sym);
            } else {
                self.local_nb.remove(&sym);
            }
            if was_sh {
                self.local_shadowed.insert(sym);
            } else {
                self.local_shadowed.remove(&sym);
            }
        }
    }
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
            let mut joined_eff = ExternalEffects::PURE;
            let mut joined_req: BTreeSet<Capability> = BTreeSet::new();
            for &u in comp {
                let idx = u.index();
                joined_nb.join_in_place(&summaries[idx].nonblocking);
                joined_eff |= summaries[idx].capabilities.effects;
                for c in &summaries[idx].capabilities.required {
                    joined_req.insert(c.clone());
                }
                for &succ in graph.successors(u) {
                    let sidx = succ.index();
                    joined_nb.join_in_place(&summaries[sidx].nonblocking);
                    joined_eff |= summaries[sidx].capabilities.effects;
                    for c in &summaries[sidx].capabilities.required {
                        joined_req.insert(c.clone());
                    }
                }
            }
            let req_vec: Vec<Capability> = joined_req.into_iter().collect();
            for &u in comp {
                let idx = u.index();
                summaries[idx].nonblocking = joined_nb.clone();
                let mut caps = CapabilitySummary {
                    effects: joined_eff | summaries[idx].effects,
                    required: req_vec.clone(),
                    passed_port_params: self.nodes[idx].passed_port_params.clone(),
                    digest: zed_hash::Digest::ZERO,
                };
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
        let mut required: Vec<Capability> = caps.iter().map(|(c, _)| c.clone()).collect();
        required.sort();
        required.dedup();
        let mut cap_sum = CapabilitySummary {
            effects: eff,
            required,
            passed_port_params: meta.passed_port_params.clone(),
            digest: zed_hash::Digest::ZERO,
        };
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
        let mut scope = PortScopeState::new(&meta.param_names);
        let mut stack = vec![ScanWork::Expr(body)];
        let mut kids = Vec::new();
        while let Some(item) = stack.pop() {
            let eid = match item {
                ScanWork::PopScope(mark) => {
                    scope.rollback(mark);
                    continue;
                }
                ScanWork::BindLocalPort(sid) => {
                    self.record_local_port_bind(sid, &mut scope);
                    continue;
                }
                ScanWork::Stmt(sid) => {
                    stack.push(ScanWork::BindLocalPort(sid));
                    self.scan_live_stmt_push_caps(
                        sid,
                        meta,
                        &scope.local_nb,
                        &scope.local_shadowed,
                        nb,
                        caps,
                    );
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
            self.wire_live_call_edges(eid, expr, u, meta, gb, nb, caps, callees);
            self.push_scan_children(expr, &scope, &mut stack, &mut kids);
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
        scope: &PortScopeState,
        stack: &mut Vec<ScanWork>,
        kids: &mut Vec<ExprId>,
    ) {
        if let Expr::Block { stmts, tail } = expr {
            stack.push(ScanWork::PopScope(scope.undo.len()));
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

    fn record_local_port_bind(&self, sid: StmtId, scope: &mut PortScopeState) {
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
                scope.bind(*sym, is_nb);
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
            Some(
                Stmt::Push { target, .. }
                | Stmt::Emit {
                    target: Some(target),
                    ..
                },
            ) => Some(target),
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
        reason = "call-edge wirer resolves direct/aliased/UFCS callees, aliased builtins, and HOF/callback args"
    )]
    fn wire_live_call_edges(
        &self,
        eid: ExprId,
        expr: &Expr,
        caller: DsNodeId,
        meta: &CapNodeMeta,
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
                callees.clear();
                self.resolve_method_nodes(eid, *method, callees);
                let is_builtin_ufcs = match self.typed {
                    Some(t) => t.selected_call(eid).is_none_or(|d| {
                        matches!(
                            self.resolved.def(d).map(|i| i.kind),
                            Some(DefKind::Prelude { .. })
                        )
                    }),
                    None => callees.is_empty(),
                };
                if is_builtin_ufcs {
                    self.record_builtin_method_effects(
                        *method,
                        *receiver,
                        &meta.passed_port_defs,
                        span,
                        nb,
                        caps,
                    );
                }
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
}
