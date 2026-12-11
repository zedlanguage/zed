//! Callee-first Tarjan SCC top-level declaration decomposition (with `O(V + E)`
//! hub nodes for overload sets), intra-SCC edge extraction for Bourdoncle WTO,
//! and overload-cache invalidation for [`crate::infer_decl`] and [`crate::rec`].

use std::collections::VecDeque;

use zed_diag::DiagDoc;
use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, WtoElem, tarjan_scc};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, OverloadSetId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::rec::{push_decl_exprs, push_expr_children_with_owner};

/// Diagnostic code: static Tier-1 value-declaration dependency cycle (`design/01-01 §2`).
pub const E_VALUE_CYCLE: &str = "E_VALUE_CYCLE";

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
    let (def_to_idx, by_name, loop_bind_decls) = index_value_decls(ast, top_decls, resolved);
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
        loop_bind_decls: &loop_bind_decls,
        chain_hubs: FastHashMap::default(),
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
            .map(|n| n.0 as usize)
            .filter(|&i| i < n)
            .collect();
        if decl_idxs.is_empty() {
            continue;
        }
        decl_idxs.sort_unstable();
        let is_recursive = decl_idxs.len() > 1
            || comp.len() > decl_idxs.len()
            || (decl_idxs.len() == 1 && self_edges[decl_idxs[0]]);
        let local_edges = if is_recursive {
            local_map.clear();
            for (local, &global) in decl_idxs.iter().enumerate() {
                local_map.insert(global, local);
            }
            extract_local_edges(graph, &decl_idxs, &local_map, self_edges, n)
        } else {
            Vec::new()
        };
        out.push(DeclScc {
            decl_indices: decl_idxs,
            is_recursive,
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

/// Builds the intra-SCC dataflow graph (`callee -> caller`).
pub(crate) fn build_scc_digraph(k: usize, local_edges: &[(usize, usize)]) -> DiGraph {
    let mut gb = DiGraphBuilder::with_nodes(k);
    for &(caller, callee) in local_edges {
        if caller < k && callee < k {
            gb.add_edge(DsNodeId(callee as u32), DsNodeId(caller as u32));
        }
    }
    gb.build()
}

/// Collects all WTO head node indices in pre-order iteratively.
pub(crate) fn collect_wto_head_indices(wto: &[WtoElem]) -> Vec<usize> {
    let mut heads = Vec::new();
    let mut stack: Vec<&WtoElem> = wto.iter().rev().collect();
    while let Some(elem) = stack.pop() {
        if let WtoElem::Component { head, body } = elem {
            heads.push(head.index());
            for child in body.iter().rev() {
                stack.push(child);
            }
        }
    }
    heads
}

/// Returns `true` when `raw_id` unwraps to a static value binding (`Decl::Bind`).
pub(crate) fn is_value_bind_decl(ast: &AstArena, raw_id: DeclId) -> bool {
    matches!(ast.decl(unwrap_decl(ast, raw_id)), Some(Decl::Bind { .. }))
}

/// Emits `E_VALUE_CYCLE` with exact shortest cycle witness path and closed repair
/// menu for any cyclic SCC containing at least one top-level `Decl::Bind`, then
/// seeds cyclic bindings with `any` so WTO never silently widens them to `never`.
pub(crate) fn emit_value_cycle_diag(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    scc: &DeclScc,
) {
    let k = scc.decl_indices.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
    for &(u, v) in &scc.local_edges {
        if u < k && v < k {
            adj[u].push(v);
        }
    }
    let start = scc
        .decl_indices
        .iter()
        .position(|&idx| is_value_bind_decl(inputs.ast, top_decls[idx]))
        .unwrap_or(0);
    let cycle_local = find_shortest_cycle(&adj, start);
    let cycle_names: Vec<String> = cycle_local
        .iter()
        .map(|&loc| decl_display_name(inputs, top_decls[scc.decl_indices[loc]]))
        .collect();
    let path_str = cycle_names.join(" -> ");
    let primary_decl = top_decls[scc.decl_indices[start]];
    let span = inputs
        .ast
        .decl_span(unwrap_decl(inputs.ast, primary_decl))
        .unwrap_or_else(Span::synthetic);
    let mut doc = DiagDoc::error(
        E_VALUE_CYCLE,
        span,
        format!("cyclic static value declaration: {path_str}"),
    );
    doc.notes.push(
        "repair: parameterize one member of the cycle as a function `f(x) = ...` with a terminating argument".to_owned(),
    );
    doc.notes.push(
        "repair: or stratify the recurrence via a `loop` generation or `IndexedDef` with explicit boundaries".to_owned(),
    );
    env.push_diag(doc);

    for &idx in &scc.decl_indices {
        let inner = unwrap_decl(inputs.ast, top_decls[idx]);
        if let Some(Decl::Bind { targets, .. }) = inputs.ast.decl(inner) {
            if let Some(def_id) = inputs.resolved.decl_def(inner) {
                env.set_def_type(def_id, env.arena.any);
            }
            let bspan = inputs.ast.decl_span(inner).unwrap_or(span);
            for t in targets {
                if let BindTarget::Name(sym) = *t
                    && let Some(d) = env.binder_def(sym, bspan)
                {
                    env.set_def_type(d, env.arena.any);
                }
            }
        }
    }
}

fn find_shortest_cycle(adj: &[Vec<usize>], start: usize) -> Vec<usize> {
    let k = adj.len();
    if adj.get(start).is_some_and(|nbrs| nbrs.contains(&start)) {
        return vec![start, start];
    }
    let mut prev: Vec<Option<usize>> = vec![None; k];
    let mut queue = VecDeque::new();
    for &nbr in adj.get(start).map(Vec::as_slice).unwrap_or(&[]) {
        if prev[nbr].is_none() {
            prev[nbr] = Some(start);
            queue.push_back(nbr);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if v == start {
                let mut rev = vec![start, u];
                let mut cur = u;
                while let Some(p) = prev[cur] {
                    rev.push(p);
                    if p == start {
                        break;
                    }
                    cur = p;
                }
                rev.reverse();
                return rev;
            }
            if prev[v].is_none() {
                prev[v] = Some(u);
                queue.push_back(v);
            }
        }
    }
    vec![start, start]
}

fn decl_display_name(inputs: &CheckInputs<'_>, raw_id: DeclId) -> String {
    let inner = unwrap_decl(inputs.ast, raw_id);
    match inputs.ast.decl(inner) {
        Some(
            Decl::Function { name, .. } | Decl::Method { name, .. } | Decl::IndexedDef { name, .. },
        ) => inputs.interner.resolve(*name).unwrap_or("?").to_owned(),
        Some(Decl::Bind { targets, .. }) => targets
            .iter()
            .find_map(|t| match *t {
                BindTarget::Name(sym) => inputs.interner.resolve(sym),
                BindTarget::Wild => None,
            })
            .unwrap_or("_")
            .to_owned(),
        _ => "?".to_owned(),
    }
}

fn unwrap_decl(ast: &AstArena, mut decl_id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
        decl_id = *decl;
    }
    decl_id
}

type IndexedDecls = (
    FastHashMap<DefId, usize>,
    FastHashMap<SymId, Vec<usize>>,
    Vec<bool>,
);

fn index_value_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> IndexedDecls {
    let mut def_to_idx: FastHashMap<DefId, usize> = FastHashMap::default();
    let mut by_name: FastHashMap<SymId, Vec<usize>> = FastHashMap::default();
    let mut loop_bind_decls = vec![false; top_decls.len()];
    let mut binder_by_span: Option<FastHashMap<(SymId, Span), DefId>> = None;
    for (idx, &raw_id) in top_decls.iter().enumerate() {
        let decl_id = unwrap_decl(ast, raw_id);
        let Some(decl) = ast.decl(decl_id) else {
            continue;
        };
        if matches!(
            decl,
            Decl::Function { .. }
                | Decl::Method { .. }
                | Decl::Bind { .. }
                | Decl::IndexedDef { .. }
        ) && let Some(def_id) = resolved.decl_def(decl_id)
        {
            def_to_idx.insert(def_id, idx);
            if let Decl::Function { name, .. } | Decl::Method { name, .. } = decl {
                by_name.entry(*name).or_default().push(idx);
            }
        }
        if let Decl::Bind { targets, value, .. } = decl {
            if matches!(ast.expr(*value), Some(Expr::Loop { .. })) {
                loop_bind_decls[idx] = true;
            }
            if targets.len() > 1 {
                let bspan = ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
                let map = binder_by_span.get_or_insert_with(|| {
                    resolved
                        .defs
                        .iter_enumerated()
                        .map(|(d, info)| ((info.name, info.span), d))
                        .collect()
                });
                for t in targets {
                    if let BindTarget::Name(sym) = *t
                        && let Some(&d) = map.get(&(sym, bspan))
                    {
                        def_to_idx.insert(d, idx);
                    }
                }
            }
        }
    }
    (def_to_idx, by_name, loop_bind_decls)
}

struct DepCollector<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    def_to_idx: &'a FastHashMap<DefId, usize>,
    by_name: &'a FastHashMap<SymId, Vec<usize>>,
    loop_bind_decls: &'a [bool],
    chain_hubs: FastHashMap<(u32, usize), usize>,
    name_hubs: FastHashMap<SymId, usize>,
    next_node: usize,
    edges: Vec<(usize, usize)>,
    self_edges: Vec<bool>,
}

impl DepCollector<'_> {
    fn collect_for_decl(&mut self, src_idx: usize, roots: &[(ExprId, Option<DefId>)]) {
        let is_loop_bind = self.loop_bind_decls.get(src_idx).copied().unwrap_or(false);
        let mut stack: Vec<(ExprId, Option<DefId>)> = roots.to_vec();
        while let Some((eid, owner)) = stack.pop() {
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            if is_loop_bind
                && let Expr::ReadFacet { receiver, .. } = expr
                && let Some(Resolution::Single(def_id)) = self.resolved.expr_resolution(*receiver)
                && self.def_to_idx.get(def_id) == Some(&src_idx)
            {
                continue;
            }
            if let Some(res) = self.resolved.expr_resolution(eid) {
                self.record_res(src_idx, res);
            }
            match expr {
                Expr::Call { args, .. }
                | Expr::MethodCall { args, .. }
                | Expr::MutMethodCall { args, .. }
                | Expr::WithFacet { args, .. } => {
                    for (i, a) in args.iter().enumerate() {
                        if a.value.is_none()
                            && let Some(r) = self.resolved.call_arg_pun_resolution(eid, i)
                        {
                            self.record_res(src_idx, r);
                        }
                    }
                }
                Expr::Record(fs) => {
                    for (i, f) in fs.iter().enumerate() {
                        if f.value.is_none()
                            && let Some(r) = self.resolved.record_field_pun_resolution(eid, i)
                        {
                            self.record_res(src_idx, r);
                        }
                    }
                }
                _ => {}
            }
            push_expr_children_with_owner(self.ast, eid, owner, &mut stack);
        }
    }

    fn record_res(&mut self, src_idx: usize, res: &Resolution) {
        match res {
            Resolution::Single(d) => {
                if let Some(&dst) = self.def_to_idx.get(d) {
                    if dst == src_idx {
                        self.self_edges[src_idx] = true;
                    } else {
                        self.edges.push((src_idx, dst));
                    }
                }
            }
            Resolution::Overload(set_id) => self.link_overload_set(src_idx, *set_id),
            Resolution::Ufcs { method_name, .. } => self.link_ufcs_name(src_idx, *method_name),
            _ => {}
        }
    }

    fn link_overload_set(&mut self, src_idx: usize, set_id: OverloadSetId) {
        let Some((first, second)) = self.resolved.overload_chains(set_id) else {
            return;
        };
        for (cid, slice) in std::iter::once(first).chain(second) {
            let key = (cid, slice.len());
            if let Some(&hub) = self.chain_hubs.get(&key) {
                self.edges.push((src_idx, hub));
            } else {
                let targets: Vec<usize> = slice
                    .iter()
                    .filter_map(|d| self.def_to_idx.get(d).copied())
                    .collect();
                if let Some(hub) = self.alloc_hub(src_idx, &targets) {
                    self.chain_hubs.insert(key, hub);
                }
            }
        }
    }

    fn link_ufcs_name(&mut self, src_idx: usize, name: SymId) {
        if let Some(&hub) = self.name_hubs.get(&name) {
            self.edges.push((src_idx, hub));
        } else if let Some(targets) = self.by_name.get(&name)
            && let Some(hub) = self.alloc_hub(src_idx, targets)
        {
            self.name_hubs.insert(name, hub);
        }
    }

    fn alloc_hub(&mut self, src_idx: usize, targets: &[usize]) -> Option<usize> {
        if targets.is_empty() {
            return None;
        }
        let hub = self.next_node;
        self.next_node += 1;
        for &dst in targets {
            self.edges.push((hub, dst));
        }
        self.edges.push((src_idx, hub));
        Some(hub)
    }
}
