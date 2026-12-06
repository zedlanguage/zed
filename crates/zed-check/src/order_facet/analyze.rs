//! Driver, configuration, resolution helpers, and dense [`OrderCapTable`]
//! finalization (`R6-01b/order-cap`, `design/04-04 §5 & §6.2`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_diag::{DiagBag, DiagDoc};
use zed_ds::{DenseMap, DiGraph, NodeId as DsNodeId};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{Capability, DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId};

use crate::effects::{EffectTable, is_builtin_or_unresolved_callee};
use crate::env::TypedUnit;

use super::capability::{CapabilityPolicy, CapabilitySummary, builtin_ambient_capability};
use super::nonblocking::{BlockingReason, NonblockingStatus, is_blocking_builtin_name};
use super::order_rules::OrderLevelFacet;
use super::{OrderCapSummary, OrderCapTable, compute_order_cap_digest};

/// Configuration for [`analyze_unit_order_cap_with_config`].
#[derive(Clone, Debug, Default)]
pub struct OrderCapConfig {
    /// Ambient capability grant policy (`CapabilityPolicy::collect_only()` by default).
    pub capability_policy: CapabilityPolicy,
    /// When `true`, `@nonblocking` functions calling `@foreign @nonblocking`
    /// (`Assumed` grade) fail with `E_NONBLOCKING_ASSUMED_STRICT`.
    pub strict_nonblocking: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum CapNodeKey {
    Def(DefId),
    Lambda(ExprId),
    TopDecl(DeclId),
}

pub(super) struct CapNodeMeta {
    pub(super) key: CapNodeKey,
    pub(super) name: String,
    pub(super) span: Span,
    pub(super) body: Option<ExprId>,
    pub(super) extra_exprs: Vec<ExprId>,
    pub(super) is_value_bind: bool,
    pub(super) declared_nonblocking: bool,
    pub(super) declared_ret_order: OrderLevelFacet,
    pub(super) direct_nb: NonblockingStatus,
    pub(super) direct_caps: Vec<(Capability, Span)>,
    pub(super) passed_port_params: Vec<SymId>,
    pub(super) passed_port_defs: FastHashSet<DefId>,
    pub(super) passed_port_names: FastHashSet<SymId>,
    pub(super) param_names: Vec<SymId>,
    pub(super) param_orders: Vec<(DefId, OrderLevelFacet)>,
}

pub(super) struct OrderCapBuilder<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: Option<&'a TypedUnit>,
    pub(super) effects: &'a EffectTable,
    pub(super) interner: &'a Interner,
    pub(super) config: &'a OrderCapConfig,
    pub(super) nodes: Vec<CapNodeMeta>,
    pub(super) node_idx: FastHashMap<CapNodeKey, u32>,
    pub(super) binder_defs: FastHashMap<(SymId, Span), DefId>,
    pub(super) nonblocking_ports: FastHashSet<DefId>,
    pub(super) top_nb_port_names: FastHashSet<SymId>,
    pub(super) raw_alias_binds: Vec<(DefId, ExprId)>,
    pub(super) fn_aliases: FastHashMap<DefId, Vec<u32>>,
    pub(super) builtin_aliases: FastHashMap<DefId, SymId>,
    pub(super) def_orders: FastHashMap<DefId, OrderLevelFacet>,
    pub(super) method_defs: FastHashMap<SymId, Vec<u32>>,
    pub(super) direct_nb_sites: Vec<NonblockingStatus>,
    pub(super) direct_cap_sites: Vec<Vec<(Capability, Span)>>,
}

/// Runs dead-branch-excluded `O(|AST| + V + E)` ordering, `@nonblocking`, and
/// capability-flow analysis with default [`OrderCapConfig`].
#[must_use]
pub fn analyze_unit_order_cap(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: Option<&TypedUnit>,
    effects: &EffectTable,
    interner: &Interner,
) -> OrderCapTable {
    analyze_unit_order_cap_with_config(
        ast,
        top_decls,
        resolved,
        typed,
        effects,
        interner,
        &OrderCapConfig::default(),
    )
}

/// Runs dead-branch-excluded `O(|AST| + V + E)` ordering, `@nonblocking`, and
/// capability-flow analysis with explicit [`OrderCapConfig`].
#[must_use]
pub fn analyze_unit_order_cap_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: Option<&TypedUnit>,
    effects: &EffectTable,
    interner: &Interner,
    config: &OrderCapConfig,
) -> OrderCapTable {
    let mut b = OrderCapBuilder::new(ast, resolved, typed, effects, interner, config);
    b.collect_unit(top_decls);
    b.resolve_collected_aliases();
    let (graph, sccs, mut summaries) = b.solve_scc_graph();

    let mut expr_orders: DenseMap<u32, OrderLevelFacet> = DenseMap::new();
    let mut expr_summaries: DenseMap<u32, OrderCapSummary> = DenseMap::new();
    let mut extra_diags: Vec<DiagDoc> = Vec::new();
    b.evaluate_all_orders_and_main(
        &sccs,
        &mut summaries,
        &mut expr_orders,
        &mut expr_summaries,
        &mut extra_diags,
    );

    let nb_violations = b.check_nonblocking_contracts(&graph, &summaries);
    let cap_violations = b.check_capability_policy(&graph, &summaries);

    let mut diags = DiagBag::new();
    for d in extra_diags {
        diags.push(d);
    }
    for v in &nb_violations {
        diags.push(v.diag.clone());
    }
    for v in &cap_violations {
        diags.push(v.diag.clone());
    }

    b.finish_table(
        summaries,
        expr_summaries,
        nb_violations,
        cap_violations,
        diags,
    )
}

impl<'a> OrderCapBuilder<'a> {
    fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        typed: Option<&'a TypedUnit>,
        effects: &'a EffectTable,
        interner: &'a Interner,
        config: &'a OrderCapConfig,
    ) -> Self {
        let mut binder_defs = FastHashMap::default();
        for (id, info) in resolved.defs.iter_enumerated() {
            if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
                binder_defs.insert((info.name, info.span), id);
            }
        }
        Self {
            ast,
            resolved,
            typed,
            effects,
            interner,
            config,
            nodes: Vec::new(),
            node_idx: FastHashMap::default(),
            binder_defs,
            nonblocking_ports: FastHashSet::default(),
            top_nb_port_names: FastHashSet::default(),
            raw_alias_binds: Vec::new(),
            fn_aliases: FastHashMap::default(),
            builtin_aliases: FastHashMap::default(),
            def_orders: FastHashMap::default(),
            method_defs: FastHashMap::default(),
            direct_nb_sites: Vec::new(),
            direct_cap_sites: Vec::new(),
        }
    }

    pub(super) fn intern_node(&mut self, meta: CapNodeMeta) -> u32 {
        if let Some(&id) = self.node_idx.get(&meta.key) {
            return id;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.node_idx.insert(meta.key, id);
        self.nodes.push(meta);
        id
    }

    pub(super) fn resolve_call_nodes(
        &self,
        call_eid: ExprId,
        callee: Option<ExprId>,
        out: &mut Vec<u32>,
    ) {
        if let Some(typed) = self.typed
            && let Some(def_id) = typed.selected_call(call_eid)
            && let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(def_id))
        {
            out.push(nid);
            return;
        }
        let target_eid = callee.unwrap_or(call_eid);
        if callee.is_some()
            && let Some(Expr::Lambda { .. }) = self.ast.expr(target_eid)
        {
            if let Some(&nid) = self.node_idx.get(&CapNodeKey::Lambda(target_eid)) {
                out.push(nid);
            }
            return;
        }
        match self.resolved.expr_resolution(target_eid) {
            Some(Resolution::Single(def_id)) => {
                if let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(*def_id))
                    && !self.nodes[nid as usize].is_value_bind
                {
                    out.push(nid);
                } else if let Some(aliased) = self.fn_aliases.get(def_id) {
                    out.extend(aliased.iter().copied());
                }
            }
            Some(Resolution::Overload(set_id)) => {
                for &d in self.resolved.overload_candidates(*set_id) {
                    if let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(d)) {
                        out.push(nid);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn resolve_method_nodes(&self, call_eid: ExprId, method: SymId, out: &mut Vec<u32>) {
        if let Some(typed) = self.typed
            && let Some(def_id) = typed.selected_call(call_eid)
            && let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(def_id))
        {
            out.push(nid);
            return;
        }
        if let Some(cands) = self.method_defs.get(&method) {
            out.extend(cands.iter().copied());
        }
    }

    pub(super) fn resolve_collected_aliases(&mut self) {
        let raw = self.raw_alias_binds.clone();
        loop {
            let mut changed = false;
            for &(def_id, value) in &raw {
                changed |= self.try_resolve_cap_alias(def_id, value);
            }
            if !changed {
                break;
            }
        }
    }

    fn try_resolve_cap_alias(&mut self, def_id: DefId, value: ExprId) -> bool {
        let Some(expr) = self.ast.expr(value) else {
            return false;
        };
        match expr {
            Expr::Lambda { .. } => {
                if let Some(&lnid) = self.node_idx.get(&CapNodeKey::Lambda(value)) {
                    let entry = self.fn_aliases.entry(def_id).or_default();
                    if !entry.contains(&lnid) {
                        entry.push(lnid);
                        return true;
                    }
                }
            }
            Expr::Name(sym) => {
                if let Some(Resolution::Single(target_def)) = self.resolved.expr_resolution(value) {
                    if let Some(&nid) = self.node_idx.get(&CapNodeKey::Def(*target_def))
                        && !self.nodes[nid as usize].is_value_bind
                    {
                        let entry = self.fn_aliases.entry(def_id).or_default();
                        if !entry.contains(&nid) {
                            entry.push(nid);
                            return true;
                        }
                        return false;
                    }
                    if let Some(aliased) = self.fn_aliases.get(target_def).cloned() {
                        let entry = self.fn_aliases.entry(def_id).or_default();
                        let mut c = false;
                        for n in aliased {
                            if !entry.contains(&n) {
                                entry.push(n);
                                c = true;
                            }
                        }
                        return c;
                    }
                    if let Some(&bsym) = self.builtin_aliases.get(target_def) {
                        return self.builtin_aliases.insert(def_id, bsym) != Some(bsym);
                    }
                }
                if is_builtin_or_unresolved_callee(self.resolved, value)
                    && let Some(name) = self.interner.resolve(*sym)
                    && (is_blocking_builtin_name(name)
                        || builtin_ambient_capability(name).is_some())
                {
                    return self.builtin_aliases.insert(def_id, *sym) != Some(*sym);
                }
            }
            _ => {}
        }
        false
    }

    pub(super) fn record_aliased_builtin_effects(
        &self,
        expr_id: ExprId,
        span: Span,
        nb: &mut NonblockingStatus,
        caps: &mut Vec<(Capability, Span)>,
    ) {
        let bsym = if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(expr_id) {
            self.builtin_aliases.get(d).copied()
        } else if let Some(Expr::Name(sym)) = self.ast.expr(expr_id)
            && is_builtin_or_unresolved_callee(self.resolved, expr_id)
        {
            Some(*sym)
        } else {
            None
        };
        let Some(sym) = bsym else {
            return;
        };
        let Some(name) = self.interner.resolve(sym) else {
            return;
        };
        if is_blocking_builtin_name(name) {
            nb.join_in_place(&NonblockingStatus::Blocking {
                reason: BlockingReason::BlockingPortOp(name.to_owned()),
                span,
            });
        }
        if let Some(cap) = builtin_ambient_capability(name) {
            caps.push((cap, span));
        }
    }

    fn finish_table(
        self,
        summaries: Vec<OrderCapSummary>,
        expr_summaries: DenseMap<u32, OrderCapSummary>,
        nonblocking_violations: Vec<super::nonblocking::NonblockingViolation>,
        capability_violations: Vec<super::capability::CapabilityViolation>,
        diags: DiagBag,
    ) -> OrderCapTable {
        let mut def_summaries = DenseMap::new();
        let mut lambda_summaries = DenseMap::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            let sum = summaries[nid].clone();
            match meta.key {
                CapNodeKey::Def(d) => {
                    let _ = def_summaries.insert(d, sum);
                }
                CapNodeKey::Lambda(e) => {
                    let _ = lambda_summaries.insert(e.0, sum);
                }
                CapNodeKey::TopDecl(_) => {}
            }
        }
        for (&def_id, ord) in &self.def_orders {
            if !def_summaries.contains_key(def_id) {
                let eff = self.effects.def_effects(def_id);
                let mut cap_sum = CapabilitySummary {
                    effects: eff,
                    required: Vec::new(),
                    passed_port_params: Vec::new(),
                    digest: zed_hash::Digest::ZERO,
                };
                cap_sum.refresh_digest();
                let mut sum = OrderCapSummary {
                    effects: eff,
                    order: ord.clone(),
                    nonblocking: NonblockingStatus::Nonblocking,
                    capabilities: cap_sum,
                    digest: zed_hash::Digest::ZERO,
                };
                sum.digest = compute_order_cap_digest(&sum);
                let _ = def_summaries.insert(def_id, sum);
            }
        }
        OrderCapTable {
            def_summaries,
            expr_summaries,
            lambda_summaries,
            nonblocking_violations,
            capability_violations,
            diags,
        }
    }
}

pub(super) fn build_reverse_adj(graph: &DiGraph, n: usize) -> Vec<Vec<usize>> {
    let mut rev = vec![Vec::new(); n];
    for u in 0..n {
        for &succ in graph.successors(DsNodeId(u as u32)) {
            rev[succ.index()].push(u);
        }
    }
    rev
}

pub(super) fn reverse_bfs_witness(
    rev: &[Vec<usize>],
    n: usize,
    seed_span: impl Fn(usize) -> Option<Span>,
) -> (Vec<Option<usize>>, Vec<Option<Span>>) {
    let mut next_hop = vec![None; n];
    let mut spans = vec![None; n];
    let mut seen = vec![false; n];
    let mut q = VecDeque::new();
    for i in 0..n {
        if let Some(sp) = seed_span(i) {
            seen[i] = true;
            spans[i] = Some(sp);
            q.push_back(i);
        }
    }
    while let Some(cur) = q.pop_front() {
        let sp = spans[cur];
        for &pred in &rev[cur] {
            if !seen[pred] {
                seen[pred] = true;
                next_hop[pred] = Some(cur);
                spans[pred] = sp;
                q.push_back(pred);
            }
        }
    }
    (next_hop, spans)
}

pub(super) fn trace_next_hop_chain(
    start: usize,
    next_hop: &[Option<usize>],
    nodes: &[CapNodeMeta],
) -> Vec<String> {
    let mut chain = Vec::new();
    let mut cur = Some(start);
    let mut steps = 0usize;
    while let Some(i) = cur {
        chain.push(nodes[i].name.clone());
        cur = next_hop[i];
        steps += 1;
        if steps > nodes.len() {
            break;
        }
    }
    chain
}
