//! DAG node wiring, budget/cap enforcement, and `O(V + E)` Tarjan SCC
//! specialized effect & fact fixpoint solver for [`SpecEngine`]
//! (`design/05-02 §2.10`).

#![forbid(unsafe_code)]

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_ds::{DiGraph, DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId};

use crate::ast_walk::{collect_expr_def_refs, unwrap_decl_id};
use crate::dag::{CompileNodeId, CompileNodeKind, EdgeKind};
use crate::eval_r1::const_val_mem_bytes;
use crate::spec::engine::{ResolvedCallEdge, SpecEngine};
use crate::spec::{
    SpecArg, SpecDeadBranches, SpecFallbackReason, SpecId, SpecKey, SpecOutcome, SpecializedUnit,
};

impl SpecEngine<'_> {
    pub(super) fn compute_fn_in_degrees(&self, top_decls: &[DeclId]) -> Vec<u32> {
        let mut in_deg = vec![0u32; self.env.fns.len()];
        let mut refs = Vec::new();
        for (fi, info) in self.env.fns.iter().enumerate() {
            refs.clear();
            collect_expr_def_refs(self.env.ast, self.env.resolved, info.body, &mut refs);
            refs.sort_unstable();
            refs.dedup();
            for &d in &refs {
                if let Some(&ti) = self.env.fn_by_def.get(&d)
                    && ti != fi
                {
                    in_deg[ti] = in_deg[ti].saturating_add(1);
                }
            }
        }
        for &raw_id in top_decls {
            let inner = unwrap_decl_id(self.env.ast, raw_id);
            let Some(root_expr) = (match self.env.ast.decl(inner) {
                Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::Push { value, .. }) => {
                    Some(*value)
                }
                _ => None,
            }) else {
                continue;
            };
            refs.clear();
            collect_expr_def_refs(self.env.ast, self.env.resolved, root_expr, &mut refs);
            for &d in &refs {
                if let Some(&ti) = self.env.fn_by_def.get(&d) {
                    in_deg[ti] = in_deg[ti].saturating_add(1);
                }
            }
        }
        in_deg
    }

    pub(super) fn check_caps_and_charge(
        &mut self,
        callee_def: DefId,
        proj: &[SpecArg],
    ) -> Option<SpecFallbackReason> {
        let count = self.clone_counts.get(&callee_def).copied().unwrap_or(0);
        if count >= self.config.k_spec {
            return Some(SpecFallbackReason::CloneCapReached);
        }
        if let Err(r) = self.budget.tick(1) {
            return Some(r);
        }
        let mut bytes = 64usize;
        for arg in proj {
            bytes = bytes.saturating_add(match arg {
                SpecArg::Const(v) => const_val_mem_bytes(v).max(16),
                SpecArg::Refined(_) => 32,
                SpecArg::Closure(_) => 8,
                SpecArg::Dynamic => 4,
            });
        }
        self.budget.charge_bytes(bytes).err()
    }

    pub(super) fn add_spec_dag_node(
        &mut self,
        callee_def: DefId,
        decl: DeclId,
        key: SpecKey,
        clone_idx: u32,
    ) -> CompileNodeId {
        let span = self.env.ast.decl_span(decl).unwrap_or_else(Span::synthetic);
        let label = self
            .env
            .resolved
            .defs
            .get(callee_def)
            .and_then(|i| self.env.interner.resolve(i.name))
            .unwrap_or("fn");
        let dag_node = self.dag.add_node(
            CompileNodeKind::PeSpecialize {
                def: callee_def,
                spec_key: key.args_hash,
            },
            format!("{label}::spec#{clone_idx}"),
            span,
        );
        if let Some(sig_node) = self.fn_sig_nodes.and_then(|m| m.get(&callee_def).copied()) {
            self.dag
                .add_edge(sig_node, dag_node, EdgeKind::PePrecondition);
        }
        dag_node
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "fallback recording threads callee def, spec id, key, DAG node, args, widened params, and reason"
    )]
    pub(super) fn record_limit_fallback_clone(
        &mut self,
        callee_def: DefId,
        spec_id: SpecId,
        key: SpecKey,
        dag_node: CompileNodeId,
        proj: Vec<SpecArg>,
        widened_params: Vec<usize>,
        reason: SpecFallbackReason,
    ) -> SpecId {
        self.fallbacks.push((callee_def, reason));
        self.key_to_spec.insert(key, SpecId::Base(callee_def));
        self.spec_sanitizers.push(false);
        self.spec_dyn_indirect.push(true);
        self.spec_call_edges.push(Vec::new());
        self.specs.push(SpecOutcome {
            id: spec_id,
            def: callee_def,
            key,
            dag_node,
            projected_args: proj,
            dead_branches: SpecDeadBranches::new(),
            live_callees: Vec::new(),
            effects: self.env.typed.def_effects(callee_def),
            facts: self.env.typed.def_fact_summary(callee_def).clone(),
            widened_params,
            knot_tied: false,
        });
        SpecId::Base(callee_def)
    }

    pub(super) fn solve_specialized_effects(mut self) -> SpecializedUnit {
        let fn_n = self.env.fns.len();
        let mut graph_data = self.build_spec_call_graph();
        let scc = tarjan_scc(&graph_data.graph);
        propagate_dyn_indirect(
            &scc.components,
            &graph_data.edges,
            &mut graph_data.dyn_indirect,
        );
        self.apply_dyn_callback_callsites(
            &graph_data.edges,
            &graph_data.dyn_indirect,
            &mut graph_data.effs,
            &mut graph_data.facts,
        );
        propagate_scc_effects(
            &graph_data.graph,
            &scc.components,
            &mut graph_data.effs,
            &mut graph_data.facts,
            &graph_data.sanitizers,
        );
        let (def_effects, def_facts) =
            self.collect_def_summaries(fn_n, &graph_data.effs, &graph_data.facts);
        SpecializedUnit {
            masks: self.masks,
            specs: self.specs,
            key_to_spec: self.key_to_spec,
            callsite_targets: self.callsite_targets,
            def_effects,
            def_facts,
            spec_nodes_spawned: self.spec_nodes_spawned,
            fallbacks: self.fallbacks,
            self_ref_cycles: Vec::new(),
        }
    }

    fn build_spec_call_graph(&self) -> SpecGraphData<'_> {
        let fn_n = self.env.fns.len();
        let spec_n = self.specs.len();
        let total = fn_n + spec_n;

        let mut effs = Vec::with_capacity(total);
        let mut facts = Vec::with_capacity(total);
        let mut sanitizers = Vec::with_capacity(total);
        let mut dyn_indirect = Vec::with_capacity(total);
        let mut edges: Vec<Vec<(&ResolvedCallEdge, usize)>> = vec![Vec::new(); total];
        let mut gb = DiGraphBuilder::with_nodes(total);

        for fi in 0..fn_n {
            let def = self.env.fns[fi].def;
            let dyn_flag = self.base_direct[fi]
                .as_ref()
                .is_none_or(|b| b.has_dynamic_indirect_call || b.limit_hit.is_some());
            dyn_indirect.push(dyn_flag);
            let can_use_live = self.spec_nodes_spawned > 0
                && self.base_direct[fi]
                    .as_ref()
                    .is_some_and(|b| b.limit_hit.is_none());
            if can_use_live && let Some(ref b) = self.base_direct[fi] {
                effs.push(b.direct_effects);
                facts.push(b.direct_facts.clone());
                sanitizers.push(b.is_sanitizer);
                for edge in &self.base_live_callees[fi] {
                    if let Some(dst) = node_index_of(edge.target, self.env.fn_by_def, fn_n) {
                        gb.add_edge(NodeId(fi as u32), NodeId(dst as u32));
                        edges[fi].push((edge, dst));
                    }
                }
            } else {
                effs.push(self.env.typed.def_effects(def));
                facts.push(self.env.typed.def_fact_summary(def).clone());
                sanitizers.push(false);
            }
        }
        for si in 0..spec_n {
            let u = fn_n + si;
            effs.push(self.specs[si].effects);
            facts.push(self.specs[si].facts.clone());
            sanitizers.push(self.spec_sanitizers[si]);
            dyn_indirect.push(self.spec_dyn_indirect[si]);
            for edge in &self.spec_call_edges[si] {
                if let Some(dst) = node_index_of(edge.target, self.env.fn_by_def, fn_n) {
                    gb.add_edge(NodeId(u as u32), NodeId(dst as u32));
                    edges[u].push((edge, dst));
                }
            }
        }
        SpecGraphData {
            effs,
            facts,
            sanitizers,
            dyn_indirect,
            edges,
            graph: gb.build(),
        }
    }

    fn apply_dyn_callback_callsites(
        &self,
        edges: &[Vec<(&ResolvedCallEdge, usize)>],
        dyn_indirect: &[bool],
        effs: &mut [ExternalEffects],
        facts: &mut [FactSummary],
    ) {
        for (u, u_edges) in edges.iter().enumerate() {
            for &(edge, dst) in u_edges {
                if !dyn_indirect[dst] {
                    continue;
                }
                effs[u] |= edge.live_cb_effects;
                facts[u].effects |= edge.live_cb_effects;
                facts[u].join_in_place(&edge.live_cb_facts);
                if edge.unpruned || edge.has_opaque_cb_arg {
                    let e = self.env.typed.expr_effects(edge.call_expr);
                    effs[u] |= e;
                    facts[u].effects |= e;
                    facts[u].join_in_place(self.env.typed.expr_fact_summary(edge.call_expr));
                }
            }
        }
    }

    fn collect_def_summaries(
        &mut self,
        fn_n: usize,
        effs: &[ExternalEffects],
        facts: &[FactSummary],
    ) -> (
        FastHashMap<DefId, ExternalEffects>,
        FastHashMap<DefId, FactSummary>,
    ) {
        let mut def_effects = FastHashMap::default();
        let mut def_facts = FastHashMap::default();
        let mut clone_join: Vec<Option<(ExternalEffects, FactSummary)>> = vec![None; fn_n];
        for si in 0..self.specs.len() {
            self.specs[si].effects = effs[fn_n + si];
            self.specs[si].facts = facts[fn_n + si].clone();
            let def = self.specs[si].def;
            if let Some(&fi) = self.env.fn_by_def.get(&def)
                && !self.base_scanned[fi]
                && !self.escaped_unit_fns.contains(&def)
            {
                let slot = clone_join[fi]
                    .get_or_insert_with(|| (ExternalEffects::PURE, FactSummary::empty()));
                slot.0 |= self.specs[si].effects;
                slot.1.join_in_place(&self.specs[si].facts);
            }
        }
        for fi in 0..fn_n {
            let def = self.env.fns[fi].def;
            if let Some((joined_eff, mut joined_facts)) = clone_join[fi].take() {
                joined_facts.effects |= joined_eff;
                def_effects.insert(def, joined_eff);
                def_facts.insert(def, joined_facts);
            } else {
                def_effects.insert(def, effs[fi]);
                def_facts.insert(def, facts[fi].clone());
            }
        }
        (def_effects, def_facts)
    }
}

struct SpecGraphData<'a> {
    effs: Vec<ExternalEffects>,
    facts: Vec<FactSummary>,
    sanitizers: Vec<bool>,
    dyn_indirect: Vec<bool>,
    edges: Vec<Vec<(&'a ResolvedCallEdge, usize)>>,
    graph: DiGraph,
}

fn propagate_dyn_indirect(
    components: &[Vec<NodeId>],
    edges: &[Vec<(&ResolvedCallEdge, usize)>],
    dyn_indirect: &mut [bool],
) {
    for comp in components {
        let mut comp_dyn = comp.iter().any(|n| dyn_indirect[n.index()]);
        for &node in comp {
            let ui = node.index();
            for &(edge, dst) in &edges[ui] {
                if edge.has_param_arg && dyn_indirect[dst] {
                    dyn_indirect[ui] = true;
                    comp_dyn = true;
                }
            }
        }
        if comp_dyn && comp.len() > 1 {
            for &node in comp {
                let ui = node.index();
                for (e, _) in &edges[ui] {
                    if e.has_param_arg {
                        dyn_indirect[ui] = true;
                        break;
                    }
                }
            }
        }
    }
}

fn propagate_scc_effects(
    graph: &DiGraph,
    components: &[Vec<NodeId>],
    effs: &mut [ExternalEffects],
    facts: &mut [FactSummary],
    sanitizers: &[bool],
) {
    for comp in components {
        let mut merged_eff = ExternalEffects::PURE;
        let mut merged_facts = FactSummary::empty();
        for &node in comp {
            let ui = node.index();
            merged_eff |= effs[ui];
            merged_facts.join_in_place(&facts[ui]);
            for &succ in graph.successors(node) {
                let vi = succ.index();
                merged_eff |= effs[vi];
                merged_facts.join_in_place(&facts[vi]);
            }
        }
        merged_facts.effects |= merged_eff;
        for &node in comp {
            let ui = node.index();
            effs[ui] = merged_eff;
            let mut member_facts = merged_facts.clone();
            if sanitizers[ui] {
                member_facts.taints.clear();
            }
            facts[ui] = member_facts;
        }
    }
}

fn node_index_of(
    target: SpecId,
    fn_by_def: &FastHashMap<DefId, usize>,
    fn_n: usize,
) -> Option<usize> {
    match target {
        SpecId::Base(d) => fn_by_def.get(&d).copied(),
        SpecId::Clone(ci) => Some(fn_n + ci as usize),
    }
}
