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
use super::annotate::{annotate_all_expr_effects, stmt_push_is_keypath};
use super::collect::{add_call_effect_edges, collect_nodes_and_ports};
use super::dead_branch::{DeadBranchTable, finalize_dead_branches};
use super::direct::classify_ast_type_is_port_struct;
use super::facts::{FactSummary, direct_expr_facts, extract_type_facts, stmt_direct_push_grant};
use super::params::compute_called_params;
use super::port_policy::{PortCommuteFacet, extract_type_port_policy, is_clock_name};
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
    pub(super) order_independent_ports: FastHashSet<DefId>,
    pub(super) port_commutes: FastHashMap<DefId, PortCommuteFacet>,
    pub(super) port_commutes_by_name: FastHashMap<SymId, PortCommuteFacet>,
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
            order_independent_ports: FastHashSet::default(),
            port_commutes: FastHashMap::default(),
            port_commutes_by_name: FastHashMap::default(),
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
                    let (ty_oi, ty_comm, ty_clock) =
                        extract_type_port_policy(self.ast, ty_id, self.interner);
                    let name_is_clock = self.interner.resolve(p.name).is_some_and(is_clock_name);
                    if ty_oi && !ty_clock && !name_is_clock {
                        self.order_independent_ports.insert(d);
                    }
                    if ty_comm != PortCommuteFacet::None {
                        self.port_commutes.insert(d, ty_comm);
                        self.port_commutes_by_name.insert(p.name, ty_comm);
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
    let full_scan = finalize_dead_branches(env, ast, top_decls, resolved, interner, &mut dead);
    let (mut table, pruned_effectful, port_commutes, port_commutes_by_name) = {
        let mut gb = GraphBuild::new(env, ast, resolved, interner, &dead);
        collect_nodes_and_ports(&mut gb, top_decls);
        let called_params = compute_called_params(&gb);
        let solved = solve_effect_scc_graph(&gb, &called_params);
        let (t, pe) = annotate_all_expr_effects(&gb, &called_params, &solved, top_decls);
        (t, pe, gb.port_commutes, gb.port_commutes_by_name)
    };
    dead.pruned_effectful_exprs = pruned_effectful;
    table.dead_branches = dead;
    table.cryptosafe_full_scan_par_bools = full_scan;
    table.port_commutes = port_commutes;
    table.port_commutes_by_name = port_commutes_by_name;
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
        scan_live_node_body(
            gb,
            body,
            u,
            called_params,
            &mut direct[nid],
            &mut direct_facts[nid],
            &mut dead_roots[nid],
            &mut builder,
            (&mut targets, &mut arg_targets),
        );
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

#[expect(
    clippy::too_many_arguments,
    reason = "live-body scanner populates direct effects, facts, dead roots, and SCC graph edges in one pass"
)]
fn scan_live_node_body(
    gb: &GraphBuild<'_>,
    body: ExprId,
    u: DsNodeId,
    called_params: &FastHashSet<(u32, usize)>,
    direct_eff: &mut ExternalEffects,
    direct_facts: &mut FactSummary,
    dead_roots: &mut Vec<ExprId>,
    builder: &mut DiGraphBuilder,
    scratch: (&mut Vec<u32>, &mut Vec<u32>),
) {
    let (targets, arg_targets) = scratch;
    let mut eff = *direct_eff;
    let (mut push_w, mut push_non_kp) = (false, false);
    let mut push_grants = Vec::new();
    walk_live_body_items(
        gb.ast,
        gb.dead,
        body,
        |eid| {
            let df = direct_expr_facts(gb, eid);
            eff |= df.effects;
            direct_facts.join_in_place(&df);
            add_call_effect_edges(gb, u, eid, called_params, builder, targets, arg_targets);
        },
        |sid| {
            if stmt_is_non_primed_push(gb.ast, sid, gb.interner) {
                push_w = true;
                push_non_kp |= !stmt_push_is_keypath(gb, sid);
                if let Some(grant) = stmt_direct_push_grant(gb.ast, sid, gb.interner) {
                    push_grants.push(grant);
                }
            }
        },
        |dead_root| dead_roots.push(dead_root),
    );
    if push_w {
        eff |= ExternalEffects::WRITES;
        direct_facts.writes_non_keypath_external |= push_non_kp;
        for grant in push_grants {
            direct_facts.insert_capability_grant(grant);
        }
    }
    direct_facts.effects |= eff;
    *direct_eff = eff;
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

/// Runs standalone `O(|AST| + V + E)` external-effect inference on a parsed and
/// resolved unit (reused by both `check_unit` and unit scaling benchmarks).
#[must_use]
pub fn analyze_unit_effects(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) -> crate::effects::EffectTable {
    let mut env = TypeEnv::new(resolved, interner);
    crate::effects::infer_unit_effects(&mut env, ast, top_decls, resolved, interner);
    env.effects
}
