//! Strictly `O(|AST| + V + E)` iterative Tarjan-SCC transitive external-effect
//! and unified fact-summary inference across live branches, direct calls, mutual
//! recursion, local functions, closures, higher-order callback parameters,
//! mutating method calls, and pure combinators (`design/03-06 §6.1`,
//! `design/04-04 §7`, `design/05-02 §2.5`).

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, CallArg, DeclId, Expr, ExprId, Param};

use crate::env::TypeEnv;
use crate::ports::PortDirection;

use super::ExternalEffects;
use super::annotate::{annotate_all_expr_effects, is_hof_call_expr};
use super::collect::collect_nodes_and_ports;
use super::dead_branch::{DeadBranchTable, finalize_dead_branches};
use super::direct::{classify_ast_type_is_port_struct, is_pure_hof_combinator};
use super::facts::{FactSummary, direct_expr_facts, extract_type_facts, stmt_direct_push_grant};
use super::params::compute_called_params;
use super::pruned_writes::compute_pruned_writes;
use super::walk::{stmt_is_non_primed_push, walk_live_body_items};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum EffNodeKey {
    Def(DefId),
    Lambda(ExprId),
}

pub(super) struct NodeMeta {
    pub(super) key: EffNodeKey,
    pub(super) body: Option<ExprId>,
    pub(super) params: Vec<(SymId, Option<DefId>)>,
    pub(super) direct: ExternalEffects,
    pub(super) direct_facts: FactSummary,
    pub(super) is_sanitizer: bool,
    /// True when this node is a value binding aliasing a callable (`cb = f` / `cb = x -> ...`).
    pub(super) is_callable_alias: bool,
}

pub(super) struct SolvedNodes {
    pub(super) effs: Vec<ExternalEffects>,
    pub(super) facts: Vec<FactSummary>,
    pub(super) pruned_writes: Vec<bool>,
}

pub(super) struct GraphBuild<'a> {
    pub(super) env: &'a TypeEnv,
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) interner: &'a Interner,
    pub(super) dead: &'a DeadBranchTable,
    pub(super) nodes: Vec<NodeMeta>,
    pub(super) node_idx: FastHashMap<EffNodeKey, u32>,
    pub(super) param_owner: FastHashMap<DefId, (u32, usize)>,
    pub(super) port_dirs: FastHashMap<DefId, PortDirection>,
    pub(super) port_struct_defs: FastHashSet<DefId>,
    pub(super) pure_struct_defs: FastHashSet<DefId>,
    pub(super) def_var_facts: FastHashMap<DefId, FactSummary>,
    pub(super) method_defs_by_name: FastHashMap<SymId, Vec<u32>>,
    pub(super) value_binds: Vec<(DefId, ExprId)>,
}

impl<'a> GraphBuild<'a> {
    fn new(
        env: &'a TypeEnv,
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        interner: &'a Interner,
        dead: &'a DeadBranchTable,
    ) -> Self {
        Self {
            env,
            ast,
            resolved,
            interner,
            dead,
            nodes: Vec::new(),
            node_idx: FastHashMap::default(),
            param_owner: FastHashMap::default(),
            port_dirs: FastHashMap::default(),
            port_struct_defs: FastHashSet::default(),
            pure_struct_defs: FastHashSet::default(),
            def_var_facts: FastHashMap::default(),
            method_defs_by_name: FastHashMap::default(),
            value_binds: Vec::new(),
        }
    }

    pub(super) fn intern_node(&mut self, key: EffNodeKey, body: Option<ExprId>) -> u32 {
        if let Some(&id) = self.node_idx.get(&key) {
            if body.is_some() && self.nodes[id as usize].body.is_none() {
                self.nodes[id as usize].body = body;
            }
            return id;
        }
        let id = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(NodeMeta {
            key,
            body,
            params: Vec::new(),
            direct: ExternalEffects::PURE,
            direct_facts: FactSummary::default(),
            is_sanitizer: false,
            is_callable_alias: false,
        });
        self.node_idx.insert(key, id);
        id
    }

    pub(super) fn register_params(&mut self, node_id: u32, params: &[Param], has_receiver: bool) {
        let offset = usize::from(has_receiver);
        let mut list = Vec::with_capacity(params.len() + offset);
        if has_receiver {
            list.push((SymId(u32::MAX), None));
        }
        for (i, p) in params.iter().enumerate() {
            let pdef = self.env.binder_def(p.name, p.span);
            let idx = i + offset;
            if let Some(d) = pdef {
                self.param_owner.insert(d, (node_id, idx));
                if let Some(ty_id) = p.ty {
                    let tf = extract_type_facts(self.ast, ty_id, self.interner);
                    if !tf.is_empty() {
                        self.def_var_facts.entry(d).or_default().join_in_place(&tf);
                    }
                    match classify_ast_type_is_port_struct(self.ast, ty_id, self.interner) {
                        Some(true) => {
                            self.port_struct_defs.insert(d);
                        }
                        Some(false) => {
                            self.pure_struct_defs.insert(d);
                        }
                        None => {}
                    }
                }
            }
            list.push((p.name, pdef));
        }
        self.nodes[node_id as usize].params = list;
    }

    pub(super) fn resolve_callable_targets(&self, expr_id: ExprId, out: &mut Vec<u32>) {
        if let Some(Expr::Lambda { .. }) = self.ast.expr(expr_id) {
            if let Some(&nid) = self.node_idx.get(&EffNodeKey::Lambda(expr_id)) {
                out.push(nid);
            }
            return;
        }
        match self.resolved.expr_resolution(expr_id) {
            Some(Resolution::Single(def_id)) => {
                if let Some(&nid) = self.node_idx.get(&EffNodeKey::Def(*def_id)) {
                    out.push(nid);
                }
            }
            Some(Resolution::Overload(set_id)) => {
                for &def_id in self.resolved.overload_candidates(*set_id) {
                    if let Some(&nid) = self.node_idx.get(&EffNodeKey::Def(def_id)) {
                        out.push(nid);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn resolve_call_callees(
        &self,
        call_id: ExprId,
        callee_expr: Option<ExprId>,
        out: &mut Vec<u32>,
    ) {
        if let Some(&def_id) = self.env.selected_calls.get(call_id.0) {
            if let Some(&nid) = self.node_idx.get(&EffNodeKey::Def(def_id)) {
                out.push(nid);
            }
            return;
        }
        if let Some(ce) = callee_expr {
            self.resolve_callable_targets(ce, out);
        }
    }

    pub(super) fn resolve_method_callees(
        &self,
        call_id: ExprId,
        method: SymId,
        out: &mut Vec<u32>,
    ) {
        if let Some(&def_id) = self.env.selected_calls.get(call_id.0) {
            if let Some(&nid) = self.node_idx.get(&EffNodeKey::Def(def_id)) {
                out.push(nid);
            }
            return;
        }
        if let Some(cands) = self.method_defs_by_name.get(&method) {
            out.extend(cands.iter().copied());
            return;
        }
        if let Some(ufcs) = self.env.ufcs_by_name.get(&method) {
            for &def_id in ufcs {
                if let Some(&nid) = self.node_idx.get(&EffNodeKey::Def(def_id)) {
                    out.push(nid);
                }
            }
        }
    }

    pub(super) fn match_arg_param_idx(
        &self,
        callee_node: u32,
        arg: &CallArg,
        pos_idx: usize,
    ) -> usize {
        if let Some(label) = arg.label {
            let params = &self.nodes[callee_node as usize].params;
            if let Some(idx) = params.iter().position(|&(n, _)| n == label) {
                return idx;
            }
        }
        pos_idx
    }

    pub(super) fn resolve_expr_param_owner(&self, expr_id: ExprId) -> Option<(u32, usize)> {
        if let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(expr_id) {
            return self.param_owner.get(def_id).copied();
        }
        None
    }
}

/// Runs `O(|AST| + V + E)` path-sensitive dead-branch resolution and transitive
/// external-effect / unified fact-summary inference on `top_decls`.
pub(crate) fn infer_unit_effects(
    env: &mut TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) {
    let mut dead = std::mem::take(&mut env.effects.dead_branches);
    finalize_dead_branches(env, ast, top_decls, resolved, interner, &mut dead);
    let (mut table, pruned_effectful) = {
        let mut gb = GraphBuild::new(env, ast, resolved, interner, &dead);
        collect_nodes_and_ports(&mut gb, top_decls);
        let called_params = compute_called_params(&gb);
        let solved = solve_effect_scc_graph(&gb, &called_params);
        annotate_all_expr_effects(&gb, &called_params, &solved, top_decls)
    };
    dead.pruned_effectful_exprs = pruned_effectful;
    table.dead_branches = dead;
    env.effects = table;
}

/// Phase B: Builds the live-only callable/closure/callback dependency graph and
/// runs ONE iterative `tarjan_scc` fixpoint in `O(V + E)`.
fn solve_effect_scc_graph(
    gb: &GraphBuild<'_>,
    called_params: &FastHashSet<(u32, usize)>,
) -> SolvedNodes {
    let mut direct: Vec<ExternalEffects> = gb.nodes.iter().map(|m| m.direct).collect();
    let mut direct_facts: Vec<FactSummary> =
        gb.nodes.iter().map(|m| m.direct_facts.clone()).collect();
    let mut dead_roots: Vec<Vec<ExprId>> = vec![Vec::new(); gb.nodes.len()];
    let mut builder = DiGraphBuilder::with_nodes(gb.nodes.len());
    let mut targets = Vec::new();
    let mut arg_targets = Vec::new();

    for (nid, meta) in gb.nodes.iter().enumerate() {
        let Some(body) = meta.body else {
            continue;
        };
        let u = DsNodeId(u32::try_from(nid).unwrap_or(u32::MAX));
        if meta.is_callable_alias {
            targets.clear();
            gb.resolve_callable_targets(body, &mut targets);
            for &t in &targets {
                builder.add_edge(u, DsNodeId(t));
            }
            continue;
        }
        let mut eff = direct[nid];
        let mut facts = std::mem::take(&mut direct_facts[nid]);
        let mut has_push_write = false;
        let mut push_grants = Vec::new();
        walk_live_body_items(
            gb.ast,
            gb.dead,
            body,
            |eid| {
                let df = direct_expr_facts(gb, eid);
                eff |= df.effects;
                facts.join_in_place(&df);
                add_call_effect_edges(
                    gb,
                    u,
                    eid,
                    called_params,
                    &mut builder,
                    &mut targets,
                    &mut arg_targets,
                );
            },
            |sid| {
                if stmt_is_non_primed_push(gb.ast, sid, gb.interner) {
                    has_push_write = true;
                    if let Some(grant) = stmt_direct_push_grant(gb.ast, sid, gb.interner) {
                        push_grants.push(grant);
                    }
                }
            },
            |dead_root| dead_roots[nid].push(dead_root),
        );
        if has_push_write {
            eff |= ExternalEffects::WRITES;
            for grant in push_grants {
                facts.insert_capability_grant(grant);
            }
        }
        facts.effects |= eff;
        direct[nid] = eff;
        direct_facts[nid] = facts;
    }

    let graph = builder.build();
    let sccs = tarjan_scc(&graph);
    propagate_sccs(
        gb,
        &graph,
        &sccs.components,
        direct,
        direct_facts,
        &dead_roots,
        called_params,
    )
}

fn propagate_sccs(
    gb: &GraphBuild<'_>,
    graph: &zed_ds::DiGraph,
    components: &[Vec<DsNodeId>],
    mut effs: Vec<ExternalEffects>,
    mut facts: Vec<FactSummary>,
    dead_roots: &[Vec<ExprId>],
    called_params: &FastHashSet<(u32, usize)>,
) -> SolvedNodes {
    for comp in components {
        let mut joined_eff = ExternalEffects::PURE;
        let mut joined_facts = FactSummary::default();
        for &u in comp {
            joined_eff |= effs[u.index()];
            joined_facts.join_in_place(&facts[u.index()]);
            for &succ in graph.successors(u) {
                joined_eff |= effs[succ.index()];
                joined_facts.join_in_place(&facts[succ.index()]);
            }
        }
        joined_facts.effects |= joined_eff;
        for &u in comp {
            effs[u.index()] = joined_eff;
            let mut node_fact = joined_facts.clone();
            if gb.nodes[u.index()].is_sanitizer {
                node_fact.taints.clear();
            }
            facts[u.index()] = node_fact;
        }
    }

    let pruned_writes = compute_pruned_writes(gb, graph, &effs, dead_roots, called_params);
    SolvedNodes {
        effs,
        facts,
        pruned_writes,
    }
}

fn add_call_effect_edges(
    gb: &GraphBuild<'_>,
    caller: DsNodeId,
    eid: ExprId,
    called_params: &FastHashSet<(u32, usize)>,
    builder: &mut DiGraphBuilder,
    targets: &mut Vec<u32>,
    arg_targets: &mut Vec<u32>,
) {
    let Some(expr) = gb.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Call { callee, args } => {
            targets.clear();
            gb.resolve_call_callees(eid, Some(*callee), targets);
            let is_hof = is_hof_call_expr(gb, *callee);
            wire_call_and_callbacks(
                gb,
                caller,
                args,
                0,
                is_hof,
                targets,
                called_params,
                builder,
                arg_targets,
            );
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            targets.clear();
            gb.resolve_method_callees(eid, *method, targets);
            let is_hof = gb
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator);
            wire_call_and_callbacks(
                gb,
                caller,
                args,
                1,
                is_hof,
                targets,
                called_params,
                builder,
                arg_targets,
            );
        }
        Expr::InfixCall { .. } => {
            targets.clear();
            gb.resolve_call_callees(eid, None, targets);
            for &t in targets.iter() {
                builder.add_edge(caller, DsNodeId(t));
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "call-edge connector threads graph context, caller, args, offset, hof flag, callees, mask, builder, and buffer"
)]
fn wire_call_and_callbacks(
    gb: &GraphBuild<'_>,
    caller: DsNodeId,
    args: &[CallArg],
    pos_offset: usize,
    is_hof: bool,
    callees: &[u32],
    called_params: &FastHashSet<(u32, usize)>,
    builder: &mut DiGraphBuilder,
    arg_targets: &mut Vec<u32>,
) {
    for &t in callees {
        builder.add_edge(caller, DsNodeId(t));
    }
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        let invokes_arg = is_hof
            || callees.iter().any(|&cn| {
                let pidx = gb.match_arg_param_idx(cn, arg, pos + pos_offset);
                called_params.contains(&(cn, pidx))
            });
        if !invokes_arg {
            continue;
        }
        arg_targets.clear();
        gb.resolve_callable_targets(val, arg_targets);
        for &at in arg_targets.iter() {
            builder.add_edge(caller, DsNodeId(at));
        }
    }
}
