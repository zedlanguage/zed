//! Callee-first Tarjan SCC top-level declaration decomposition (with `O(V + E)`
//! hub nodes for overload sets), intra-SCC edge extraction for Bourdoncle WTO,
//! and overload-cache invalidation for [`crate::infer_decl`] and [`crate::rec`].

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, OverloadSetId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};

use crate::env::TypeEnv;
use crate::rec::{push_decl_exprs, push_expr_children_with_owner};

/// One strongly connected component of top-level declarations in callee-first order.
#[derive(Clone, Debug)]
pub(crate) struct DeclScc {
    /// Sorted indices into `top_decls` belonging to this SCC.
    pub(crate) decl_indices: Vec<usize>,
    /// True iff this SCC is cyclic (`decl_indices.len() > 1` or self-recursive).
    pub(crate) is_recursive: bool,
    /// Intra-SCC `(local_caller, local_callee)` edges among `0..decl_indices.len()`.
    pub(crate) local_edges: Vec<(usize, usize)>,
}

/// Evicts any cached overload-set intersection types that contain `def_id`
/// after an unannotated callable's inferred return type updates.
pub(crate) fn invalidate_overload_cache(env: &mut TypeEnv, resolved: &ResolvedUnit, def_id: DefId) {
    if env.overload_set_tys.is_empty() {
        return;
    }
    env.overload_set_tys.retain(|&sid, _| {
        !resolved
            .overload_set(OverloadSetId(sid))
            .is_some_and(|s| s.candidates.contains(&def_id))
    });
}

/// Decomposes `top_decls` into callee-first Tarjan SCCs (`O(V + E)` using hub
/// nodes for overload and UFCS sets) preserving SCC boundaries and intra-SCC
/// call edges for Bourdoncle WTO widening fixpoints.
pub(crate) fn order_top_decls_sccs(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> Vec<DeclScc> {
    let n = top_decls.len();
    if n == 0 {
        return Vec::new();
    }
    let (def_to_idx, by_name) = index_value_decls(ast, top_decls, resolved);
    if def_to_idx.is_empty() {
        return (0..n)
            .map(|i| DeclScc {
                decl_indices: vec![i],
                is_recursive: false,
                local_edges: Vec::new(),
            })
            .collect();
    }

    let mut collector = DepCollector {
        ast,
        resolved,
        def_to_idx: &def_to_idx,
        by_name: &by_name,
        set_hubs: FastHashMap::default(),
        name_hubs: FastHashMap::default(),
        next_node: n,
        edges: Vec::new(),
        self_edges: vec![false; n],
    };
    let mut roots = Vec::new();
    for (idx, &raw_id) in top_decls.iter().enumerate() {
        roots.clear();
        push_decl_exprs(ast, raw_id, None, &mut roots);
        collector.collect_for_decl(idx, &roots);
    }

    let mut gb = DiGraphBuilder::with_nodes(collector.next_node);
    for (u, v) in collector.edges {
        gb.add_edge(DsNodeId(u as u32), DsNodeId(v as u32));
    }
    let graph = gb.build();
    let sccs = tarjan_scc(&graph);
    build_decl_sccs(&graph, &sccs.components, &collector.self_edges, n)
}

fn build_decl_sccs(
    graph: &DiGraph,
    components: &[Vec<DsNodeId>],
    self_edges: &[bool],
    n: usize,
) -> Vec<DeclScc> {
    let mut out = Vec::with_capacity(components.len());
    let mut local_map: FastHashMap<usize, usize> = FastHashMap::default();

    for comp in components {
        let mut decl_idxs: Vec<usize> = comp
            .iter()
            .map(|node| node.0 as usize)
            .filter(|&i| i < n)
            .collect();
        if decl_idxs.is_empty() {
            continue;
        }
        decl_idxs.sort_unstable();
        let has_hub_cycle = comp.len() > decl_idxs.len();
        let is_recursive = decl_idxs.len() > 1
            || has_hub_cycle
            || (decl_idxs.len() == 1 && self_edges[decl_idxs[0]]);
        if !is_recursive {
            out.push(DeclScc {
                decl_indices: decl_idxs,
                is_recursive: false,
                local_edges: Vec::new(),
            });
            continue;
        }

        local_map.clear();
        for (local, &global) in decl_idxs.iter().enumerate() {
            local_map.insert(global, local);
        }
        let local_edges = extract_local_edges(graph, &decl_idxs, &local_map, self_edges, n);
        out.push(DeclScc {
            decl_indices: decl_idxs,
            is_recursive: true,
            local_edges,
        });
    }
    out
}

fn extract_local_edges(
    graph: &DiGraph,
    decl_idxs: &[usize],
    local_map: &FastHashMap<usize, usize>,
    self_edges: &[bool],
    n: usize,
) -> Vec<(usize, usize)> {
    let mut local_edges = Vec::new();
    for (u_local, &u_global) in decl_idxs.iter().enumerate() {
        if self_edges[u_global] {
            local_edges.push((u_local, u_local));
        }
        for &nbr in graph.successors(DsNodeId(u_global as u32)) {
            let v_global = nbr.0 as usize;
            if v_global < n {
                if let Some(&v_local) = local_map.get(&v_global) {
                    local_edges.push((u_local, v_local));
                }
            } else {
                // One-hop hub expansion restricted to members of this cyclic SCC.
                for &hub_dst in graph.successors(nbr) {
                    if let Some(&v_local) = local_map.get(&(hub_dst.0 as usize)) {
                        local_edges.push((u_local, v_local));
                    }
                }
            }
        }
    }
    local_edges.sort_unstable();
    local_edges.dedup();
    local_edges
}

fn index_value_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> (FastHashMap<DefId, usize>, FastHashMap<SymId, Vec<usize>>) {
    let mut def_to_idx: FastHashMap<DefId, usize> = FastHashMap::default();
    let mut by_name: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
    for (idx, &raw_id) in top_decls.iter().enumerate() {
        let mut decl_id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
            decl_id = *decl;
        }
        match ast.decl(decl_id) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
                if let Some(def_id) = resolved.decl_def(decl_id) {
                    def_to_idx.insert(def_id, idx);
                    by_name.entry(*name).or_default().push(idx);
                }
            }
            Some(Decl::Bind { .. }) => {
                if let Some(def_id) = resolved.decl_def(decl_id) {
                    def_to_idx.insert(def_id, idx);
                }
            }
            _ => {}
        }
    }
    (def_to_idx, by_name)
}

struct DepCollector<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    def_to_idx: &'a FastHashMap<DefId, usize>,
    by_name: &'a FastHashMap<SymId, Vec<usize>>,
    set_hubs: FastHashMap<OverloadSetId, usize>,
    name_hubs: FastHashMap<SymId, usize>,
    next_node: usize,
    edges: Vec<(usize, usize)>,
    self_edges: Vec<bool>,
}

impl DepCollector<'_> {
    fn collect_for_decl(&mut self, src_idx: usize, roots: &[(ExprId, Option<DefId>)]) {
        let mut stack: Vec<(ExprId, Option<DefId>)> = roots.to_vec();
        while let Some((eid, owner)) = stack.pop() {
            match self.resolved.expr_resolution(eid) {
                Some(Resolution::Single(def_id)) => {
                    if let Some(&dst) = self.def_to_idx.get(def_id) {
                        if dst == src_idx {
                            self.self_edges[src_idx] = true;
                        } else {
                            self.edges.push((src_idx, dst));
                        }
                    }
                }
                Some(Resolution::Overload(set_id)) => self.link_overload_set(src_idx, *set_id),
                Some(Resolution::Ufcs { method_name, .. }) => {
                    self.link_ufcs_name(src_idx, *method_name);
                }
                _ => {}
            }
            push_expr_children_with_owner(self.ast, eid, owner, &mut stack);
        }
    }

    fn link_overload_set(&mut self, src_idx: usize, set_id: OverloadSetId) {
        if let Some(&hub) = self.set_hubs.get(&set_id) {
            self.edges.push((src_idx, hub));
            return;
        }
        let Some(set) = self.resolved.overload_set(set_id) else {
            return;
        };
        let targets: Vec<usize> = set
            .candidates
            .iter()
            .filter_map(|d| self.def_to_idx.get(d).copied())
            .collect();
        if targets.is_empty() {
            return;
        }
        let hub = self.next_node;
        self.next_node += 1;
        self.set_hubs.insert(set_id, hub);
        for dst in targets {
            self.edges.push((hub, dst));
        }
        self.edges.push((src_idx, hub));
    }

    fn link_ufcs_name(&mut self, src_idx: usize, name: SymId) {
        if let Some(&hub) = self.name_hubs.get(&name) {
            self.edges.push((src_idx, hub));
            return;
        }
        let Some(targets) = self.by_name.get(&name) else {
            return;
        };
        let hub = self.next_node;
        self.next_node += 1;
        self.name_hubs.insert(name, hub);
        for &dst in targets {
            self.edges.push((hub, dst));
        }
        self.edges.push((src_idx, hub));
    }
}
