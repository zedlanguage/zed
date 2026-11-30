//! Fact-level interleaved compilation DAG (`CompileDag`) built on `zed-ds`
//! CSR graphs, Tarjan SCC condensation, Kahn topological ranking, and
//! Bourdoncle Weak Topological Ordering (WTO).

use std::collections::VecDeque;

use zed_ds::{
    Arena, DiGraph, DiGraphBuilder, Id, NodeId, WtoElem, bourdoncle_wto_all, tarjan_scc, topo_sort,
};
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::ConstVal;

/// Compact `Copy` handle for a fact node in [`CompileDag`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CompileNodeId(pub u32);

impl Id for CompileNodeId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

/// Stratification class of a compilation DAG node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeClass {
    /// Monotone fixpoint node (may participate in purely iterable SCCs solved via WTO).
    Iterable,
    /// Single-shot node publishing one immutable result (cycles through `Once` are refused).
    Once,
}

/// Fine-grained compiler fact represented by a node in [`CompileDag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileNodeKind {
    /// Lexical resolution / dependency summary for a definition (Iterable).
    Resolve(DefId),
    /// Declared or inferred signature / alias fact (Iterable).
    Sig(DefId),
    /// Abstract domain fixpoint over an SCC (Iterable).
    Domains(u32),
    /// Purity / termination effect fact over an SCC (Iterable).
    Effects(u32),
    /// Checking a declaration body or binding frontier (Once).
    CheckDecl {
        /// Declaration handle.
        decl: DeclId,
        /// Optional primary definition handle.
        def: Option<DefId>,
    },
    /// Checking a standalone expression/arm frontier (Once).
    CheckExpr {
        /// Enclosing declaration handle.
        decl: DeclId,
        /// Target expression handle.
        expr: ExprId,
    },
    /// Branch guard evaluation & dead-arm pruner (Once, PE-capable).
    GuardSelect {
        /// Enclosing declaration handle.
        decl: DeclId,
        /// `if` expression handle.
        if_expr: ExprId,
        /// Optional child node owning the `then` branch.
        then_node: Option<CompileNodeId>,
        /// Optional child node owning the `else` branch.
        else_node: Option<CompileNodeId>,
    },
    /// Content-addressed compile-time partial evaluation node (Once, PE).
    EvalPe {
        /// Expression to partially evaluate.
        expr: ExprId,
        /// Optional binding definition settled by this PE node.
        def: Option<DefId>,
        /// Canonical BLAKE3 content key for deduplication.
        key_hash: Digest,
    },
    /// ZIR elaboration node for a settled declaration (Once).
    Elab(DeclId),
}

impl CompileNodeKind {
    /// Returns the stratification class ([`NodeClass::Iterable`] vs [`NodeClass::Once`]).
    #[must_use]
    pub const fn class(&self) -> NodeClass {
        match self {
            Self::Resolve(_) | Self::Sig(_) | Self::Domains(_) | Self::Effects(_) => {
                NodeClass::Iterable
            }
            Self::CheckDecl { .. }
            | Self::CheckExpr { .. }
            | Self::GuardSelect { .. }
            | Self::EvalPe { .. }
            | Self::Elab(_) => NodeClass::Once,
        }
    }

    /// Returns `true` when this node starts as a partial-evaluation / guard barrier node.
    #[must_use]
    pub const fn is_initial_pe(&self) -> bool {
        matches!(self, Self::EvalPe { .. } | Self::GuardSelect { .. })
    }
}

/// Directed edge taxonomy between [`CompileDag`] fact nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EdgeKind {
    /// Hard ordering dependency (`u` must settle before `v` can run).
    HardDep,
    /// Precondition authorizing a PE node to execute (checked & pure upstream).
    PePrecondition,
    /// Outcome edge from a PE/Guard node to a consumer (carries a PE barrier).
    PeOutcome,
    /// Dynamically registered demand edge from checking to an upstream fact.
    DynamicDemand,
}

/// Lifecycle state of a single [`CompileDag`] node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeStatus {
    /// Waiting on incoming dependencies or upstream PE barriers.
    Pending,
    /// Queued in `ready_check_q` (`unresolved_deps == 0 && pe_dirty_preds == 0`).
    InReadyCheck,
    /// Queued in `ready_pe_q` (`unresolved_deps == 0`).
    InReadyPe,
    /// Settled with static types/domains only (no concrete compile-time value).
    FinalDynamic,
    /// Settled with a concrete compile-time constant value.
    FinalStatic(ConstVal),
    /// PE declined (resource limit, impurity, or non-static input); types remain valid.
    Residualized,
    /// Dead branch arm skipped permanently before checking.
    Pruned,
    /// Refused because it lies on a cycle containing at least one [`NodeClass::Once`] node.
    Refused,
    /// Downstream of a refused or type-errored dependency.
    Poisoned,
}

impl NodeStatus {
    /// Returns `true` once the node has reached a terminal settled state.
    #[must_use]
    pub const fn is_settled(&self) -> bool {
        matches!(
            self,
            Self::FinalDynamic
                | Self::FinalStatic(_)
                | Self::Residualized
                | Self::Pruned
                | Self::Refused
                | Self::Poisoned
        )
    }
}

/// Metadata stored per vertex in [`CompileDag`].
#[derive(Clone, Debug)]
pub struct CompileNode {
    /// Semantic compiler fact kind.
    pub kind: CompileNodeKind,
    /// Human-readable label for diagnostics and cycle witnesses.
    pub label: String,
    /// Primary source span associated with this fact.
    pub span: Span,
}

/// Deterministic shortest-cycle witness through a canonically chosen `Once` node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleWitness {
    /// Canonically smallest `Once` node anchoring the cycle.
    pub once_node: CompileNodeId,
    /// Ordered cycle path `[once_node, ..., once_node]`.
    pub cycle_nodes: Vec<CompileNodeId>,
}

/// Condensed stratification analysis produced by [`CompileDag::analyze`].
#[derive(Clone, Debug)]
pub struct DagAnalysis {
    /// Topological rank per node (condensed SCCs share rank, ascending along DAG edges).
    pub topo_rank: Vec<u32>,
    /// Multi-node purely iterable SCCs (each solved once via Bourdoncle WTO).
    pub iterable_sccs: Vec<Vec<CompileNodeId>>,
    /// Maps each node index to its owning `iterable_sccs` index, if any.
    pub node_iterable_scc: Vec<Option<usize>>,
}

/// Flat-arena fact-level compilation DAG (`O(V + E)` storage and condensation).
#[derive(Clone, Debug, Default)]
pub struct CompileDag {
    nodes: Arena<CompileNodeId, CompileNode>,
    out_edges: Vec<Vec<(CompileNodeId, EdgeKind)>>,
    in_edges: Vec<Vec<(CompileNodeId, EdgeKind)>>,
    edge_set: FastHashSet<(CompileNodeId, CompileNodeId, EdgeKind)>,
}

impl CompileDag {
    /// Creates an empty compilation DAG.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a new fact node and returns its [`CompileNodeId`].
    pub fn add_node(
        &mut self,
        kind: CompileNodeKind,
        label: impl Into<String>,
        span: Span,
    ) -> CompileNodeId {
        let id = self.nodes.push(CompileNode {
            kind,
            label: label.into(),
            span,
        });
        self.out_edges.push(Vec::new());
        self.in_edges.push(Vec::new());
        id
    }

    /// Adds a directed edge `from -> to` of kind `kind`, ignoring exact duplicate edges in `O(1)`.
    pub fn add_edge(&mut self, from: CompileNodeId, to: CompileNodeId, kind: EdgeKind) {
        let f = from.index();
        let t = to.index();
        if f >= self.nodes.len() || t >= self.nodes.len() {
            return;
        }
        if self.edge_set.insert((from, to, kind)) {
            self.out_edges[f].push((to, kind));
            self.in_edges[t].push((from, kind));
        }
    }

    /// Returns the total number of fact nodes in the DAG.
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when the DAG has zero nodes.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Returns metadata for `id`, if present.
    #[must_use]
    pub fn node(&self, id: CompileNodeId) -> Option<&CompileNode> {
        self.nodes.get(id)
    }

    /// Returns outgoing edges `(target, kind)` from `id`.
    #[must_use]
    pub fn outgoing(&self, id: CompileNodeId) -> &[(CompileNodeId, EdgeKind)] {
        self.out_edges.get(id.index()).map_or(&[], Vec::as_slice)
    }

    /// Returns incoming edges `(source, kind)` into `id`.
    #[must_use]
    pub fn incoming(&self, id: CompileNodeId) -> &[(CompileNodeId, EdgeKind)] {
        self.in_edges.get(id.index()).map_or(&[], Vec::as_slice)
    }

    /// Builds a CSR [`DiGraph`] view over all nodes and edges in `O(V + E)`.
    #[must_use]
    pub fn to_digraph(&self) -> DiGraph {
        let mut b = DiGraphBuilder::with_nodes(self.len());
        for (u_idx, outs) in self.out_edges.iter().enumerate() {
            for &(v, _) in outs {
                b.add_edge(NodeId(u_idx as u32), NodeId(v.0));
            }
        }
        b.build()
    }

    /// Computes condensed SCCs, topological ranks via `zed_ds::tarjan_scc` +
    /// `zed_ds::topo_sort`, and identifies purely iterable cyclic SCCs.
    #[must_use]
    pub fn analyze(&self) -> DagAnalysis {
        let scc = tarjan_scc(&self.to_digraph());
        let num_c = scc.components.len();
        let mut cond_b = DiGraphBuilder::with_nodes(num_c);
        for (u_idx, outs) in self.out_edges.iter().enumerate() {
            let cu = scc.component_of[u_idx];
            for &(v, _) in outs {
                let cv = scc.component_of[v.index()];
                if cu != cv {
                    cond_b.add_edge(NodeId(cu), NodeId(cv));
                }
            }
        }
        let order = topo_sort(&cond_b.build()).unwrap_or_default();
        let mut comp_rank = vec![0u32; num_c];
        for (rank, cid) in order.into_iter().enumerate() {
            comp_rank[cid.index()] = rank as u32;
        }
        let topo_rank = scc
            .component_of
            .iter()
            .map(|&c| comp_rank[c as usize])
            .collect();
        let (iterable_sccs, node_iterable_scc) = self.collect_iterable_sccs(&scc.components);
        DagAnalysis {
            topo_rank,
            iterable_sccs,
            node_iterable_scc,
        }
    }

    fn collect_iterable_sccs(
        &self,
        components: &[Vec<NodeId>],
    ) -> (Vec<Vec<CompileNodeId>>, Vec<Option<usize>>) {
        let mut iterable_sccs = Vec::new();
        let mut node_iterable_scc = vec![None; self.len()];
        for comp in components {
            let is_cyclic = comp.len() > 1
                || comp
                    .first()
                    .is_some_and(|&u| self.out_edges[u.index()].iter().any(|&(v, _)| v.0 == u.0));
            let all_iterable = is_cyclic
                && comp.iter().all(|&u| {
                    self.node(CompileNodeId(u.0))
                        .is_some_and(|nd| nd.kind.class() == NodeClass::Iterable)
                });
            if all_iterable {
                let scc_idx = iterable_sccs.len();
                let mut members: Vec<CompileNodeId> =
                    comp.iter().map(|&u| CompileNodeId(u.0)).collect();
                members.sort();
                for &m in &members {
                    node_iterable_scc[m.index()] = Some(scc_idx);
                }
                iterable_sccs.push(members);
            }
        }
        (iterable_sccs, node_iterable_scc)
    }

    /// Computes Bourdoncle Weak Topological Ordering (`zed_ds::bourdoncle_wto_all`)
    /// for a purely iterable SCC's member list in `O(|members| + |E_scc|)`.
    #[must_use]
    pub fn compute_iterable_wto(&self, members: &[CompileNodeId]) -> Vec<WtoElem> {
        let mut local_idx: FastHashMap<CompileNodeId, u32> =
            FastHashMap::with_capacity_and_hasher(members.len(), Default::default());
        for (idx, &m) in members.iter().enumerate() {
            local_idx.insert(m, idx as u32);
        }
        let mut b = DiGraphBuilder::with_nodes(members.len());
        for (src_local, &m) in members.iter().enumerate() {
            for &(dst, _) in self.outgoing(m) {
                if let Some(&dst_local) = local_idx.get(&dst) {
                    b.add_edge(NodeId(src_local as u32), NodeId(dst_local));
                }
            }
        }
        bourdoncle_wto_all(&b.build())
    }

    /// Isolates every bottom waiting SCC containing at least one [`NodeClass::Once`]
    /// node via `zed_ds::tarjan_scc` and extracts a deterministic shortest-cycle
    /// BFS witness anchored at the canonically smallest `Once` vertex.
    #[must_use]
    pub fn extract_once_cycle_witnesses(&self, waiting: &[bool]) -> Vec<CycleWitness> {
        let (wait_nodes, to_local, g) = self.build_waiting_subgraph(waiting);
        if wait_nodes.is_empty() {
            return Vec::new();
        }
        let scc = tarjan_scc(&g);
        let mut witnesses = Vec::new();
        for comp in &scc.components {
            let mut members: Vec<usize> = comp.iter().map(|n| n.index()).collect();
            members.sort_unstable();
            let in_comp = |loc: usize| members.binary_search(&loc).is_ok();
            let has_external_pred = members.iter().any(|&u_loc| {
                self.incoming(wait_nodes[u_loc]).iter().any(|&(p_glob, _)| {
                    to_local[p_glob.index()].is_some_and(|p_loc| !in_comp(p_loc as usize))
                })
            });
            if has_external_pred {
                continue;
            }
            let Some(&anchor_loc) = members.iter().find(|&&loc| {
                self.node(wait_nodes[loc])
                    .is_some_and(|nd| nd.kind.class() == NodeClass::Once)
            }) else {
                continue;
            };
            if let Some(path) = shortest_cycle_bfs(&g, anchor_loc, &wait_nodes, &in_comp) {
                witnesses.push(CycleWitness {
                    once_node: wait_nodes[anchor_loc],
                    cycle_nodes: path,
                });
            }
        }
        witnesses.sort_by_key(|w| w.once_node);
        witnesses
    }

    fn build_waiting_subgraph(
        &self,
        waiting: &[bool],
    ) -> (Vec<CompileNodeId>, Vec<Option<u32>>, DiGraph) {
        let mut wait_nodes = Vec::new();
        let mut to_local = vec![None; self.len()];
        for (i, &is_w) in waiting.iter().enumerate() {
            if is_w {
                to_local[i] = Some(wait_nodes.len() as u32);
                wait_nodes.push(CompileNodeId(i as u32));
            }
        }
        let mut b = DiGraphBuilder::with_nodes(wait_nodes.len());
        for (u_loc, &u_glob) in wait_nodes.iter().enumerate() {
            for &(v_glob, _) in self.outgoing(u_glob) {
                if let Some(v_loc) = to_local[v_glob.index()] {
                    b.add_edge(NodeId(u_loc as u32), NodeId(v_loc));
                }
            }
        }
        (wait_nodes, to_local, b.build())
    }
}

fn shortest_cycle_bfs(
    g: &DiGraph,
    start: usize,
    wait_nodes: &[CompileNodeId],
    in_comp: &impl Fn(usize) -> bool,
) -> Option<Vec<CompileNodeId>> {
    let n = g.node_count();
    let mut parent: Vec<Option<usize>> = vec![None; n];
    let mut visited = vec![false; n];
    let mut q = VecDeque::new();

    for &succ in g.successors(NodeId(start as u32)) {
        let s = succ.index();
        if !in_comp(s) {
            continue;
        }
        if s == start {
            return Some(vec![wait_nodes[start], wait_nodes[start]]);
        }
        if !visited[s] {
            visited[s] = true;
            parent[s] = Some(start);
            q.push_back(s);
        }
    }

    while let Some(u) = q.pop_front() {
        for &succ in g.successors(NodeId(u as u32)) {
            let v = succ.index();
            if !in_comp(v) {
                continue;
            }
            if v == start {
                return Some(reconstruct_cycle(start, u, &parent, wait_nodes));
            }
            if !visited[v] {
                visited[v] = true;
                parent[v] = Some(u);
                q.push_back(v);
            }
        }
    }
    None
}

fn reconstruct_cycle(
    start: usize,
    end: usize,
    parent: &[Option<usize>],
    wait_nodes: &[CompileNodeId],
) -> Vec<CompileNodeId> {
    let mut rev = vec![wait_nodes[start], wait_nodes[end]];
    let mut cur = end;
    while let Some(p) = parent[cur] {
        rev.push(wait_nodes[p]);
        if p == start {
            break;
        }
        cur = p;
    }
    rev.reverse();
    rev
}
