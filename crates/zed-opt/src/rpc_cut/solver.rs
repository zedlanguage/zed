//! Strictly iterative Dinic `s-t` min-cut solver, hard security/capability
//! feasibility pre-check, `#contractMismatch` handshake check, and independent
//! `O(V + E)` cut verifier.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;

use super::model::{
    AuthorityPin, CutDirection, CutEdge, RpcCutError, RpcCutPlan, RpcEdge, RpcGraph, RpcNode,
    RpcSide, hash_cut_plan, hash_handshake,
};

/// Sentinel capacity strictly above any valid finite cut sum (`MAX_RPC_EDGES * MAX_WIRE_COST`).
const INF_CAP: u64 = 1u64 << 54;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HardConstraint {
    Secret,
    Capability,
    NonSerializable,
}

fn edge_hard_constraint(nodes: &[RpcNode], edge: &RpcEdge) -> Option<HardConstraint> {
    let u = &nodes[edge.src.0 as usize];
    let v = &nodes[edge.dst.0 as usize];
    if edge.secret_payload || u.secret || v.secret {
        return Some(HardConstraint::Secret);
    }
    if u.capability_bearing || v.capability_bearing {
        return Some(HardConstraint::Capability);
    }
    if !edge.grammar_serializable {
        return Some(HardConstraint::NonSerializable);
    }
    None
}

fn hard_constraint_error(kind: HardConstraint, edge_index: usize) -> RpcCutError {
    match kind {
        HardConstraint::Secret => RpcCutError::SecretLeakAcrossBoundary { edge_index },
        HardConstraint::Capability => RpcCutError::CapabilityLeakAcrossBoundary { edge_index },
        HardConstraint::NonSerializable => RpcCutError::UncuttableGrammarBoundary { edge_index },
    }
}

/// Fail-closed `O(V + E)` BFS over uncuttable edges checking whether any
/// `ClientOnly` node is forced into the same partition as a `ServerOnly` node.
fn check_hard_constraint_feasibility(graph: &RpcGraph) -> Result<(), RpcCutError> {
    let n = graph.nodes.len();
    let mut hard_adj: Vec<Vec<(usize, usize, HardConstraint)>> = vec![Vec::new(); n];
    for (edge_idx, e) in graph.edges.iter().enumerate() {
        if let Some(kind) = edge_hard_constraint(&graph.nodes, e) {
            let u = e.src.0 as usize;
            let v = e.dst.0 as usize;
            hard_adj[u].push((v, edge_idx, kind));
            hard_adj[v].push((u, edge_idx, kind));
        }
    }

    let mut visited = vec![false; n];
    let mut queue: Vec<(usize, Option<(usize, HardConstraint)>)> = Vec::new();
    for (idx, node) in graph.nodes.iter().enumerate() {
        if node.authority == AuthorityPin::ClientOnly {
            visited[idx] = true;
            queue.push((idx, None));
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let (u, first_witness) = queue[head];
        head += 1;
        for &(v, edge_idx, kind) in &hard_adj[u] {
            let witness = match first_witness {
                Some((prev_idx, HardConstraint::Secret)) => (prev_idx, HardConstraint::Secret),
                Some((prev_idx, prev_kind)) if kind != HardConstraint::Secret => {
                    (prev_idx, prev_kind)
                }
                _ => (edge_idx, kind),
            };
            if graph.nodes[v].authority == AuthorityPin::ServerOnly {
                return Err(hard_constraint_error(witness.1, witness.0));
            }
            if !visited[v] {
                visited[v] = true;
                queue.push((v, Some(witness)));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct FlowEdge {
    to: usize,
    rev: usize,
    cap: u64,
}

struct DinicNet {
    adj: Vec<Vec<FlowEdge>>,
    level: Vec<u32>,
    cur_arc: Vec<usize>,
}

impl DinicNet {
    fn new(num_verts: usize) -> Self {
        Self {
            adj: vec![Vec::new(); num_verts],
            level: vec![u32::MAX; num_verts],
            cur_arc: vec![0; num_verts],
        }
    }

    fn add_directed(&mut self, u: usize, v: usize, cap: u64) {
        let rev_u = self.adj[v].len();
        let rev_v = self.adj[u].len();
        self.adj[u].push(FlowEdge {
            to: v,
            rev: rev_u,
            cap,
        });
        self.adj[v].push(FlowEdge {
            to: u,
            rev: rev_v,
            cap: 0,
        });
    }

    fn add_undirected(&mut self, u: usize, v: usize, cap: u64) {
        let rev_u = self.adj[v].len();
        let rev_v = self.adj[u].len();
        self.adj[u].push(FlowEdge {
            to: v,
            rev: rev_u,
            cap,
        });
        self.adj[v].push(FlowEdge {
            to: u,
            rev: rev_v,
            cap,
        });
    }

    fn bfs_levels(&mut self, src: usize, sink: usize) -> bool {
        self.level.fill(u32::MAX);
        self.level[src] = 0;
        let mut queue = Vec::with_capacity(self.adj.len());
        queue.push(src);
        let mut head = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let next_lvl = self.level[u] + 1;
            for e in &self.adj[u] {
                if e.cap > 0 && self.level[e.to] == u32::MAX {
                    self.level[e.to] = next_lvl;
                    queue.push(e.to);
                }
            }
        }
        self.level[sink] != u32::MAX
    }

    /// Strictly iterative Dinic blocking flow using explicit path stacks and
    /// `cur_arc` dead-end pruning (zero native recursion).
    fn blocking_flow(&mut self, src: usize, sink: usize) -> u64 {
        self.cur_arc.fill(0);
        let mut path_nodes: Vec<usize> = vec![src];
        let mut path_edges: Vec<usize> = Vec::new();
        let mut pushed_total = 0u64;

        while let Some(&u) = path_nodes.last() {
            if u == sink {
                let bn = self.augment_path(&path_nodes, &path_edges);
                pushed_total = pushed_total.saturating_add(bn.0);
                path_edges.truncate(bn.1);
                path_nodes.truncate(bn.1 + 1);
                continue;
            }
            let mut advanced = false;
            while self.cur_arc[u] < self.adj[u].len() {
                let ei = self.cur_arc[u];
                let e = self.adj[u][ei];
                if e.cap > 0 && self.level[e.to] == self.level[u] + 1 {
                    path_edges.push(ei);
                    path_nodes.push(e.to);
                    advanced = true;
                    break;
                }
                self.cur_arc[u] += 1;
            }
            if !advanced {
                self.level[u] = u32::MAX;
                path_nodes.pop();
                if path_edges.pop().is_some()
                    && let Some(&parent) = path_nodes.last()
                {
                    self.cur_arc[parent] += 1;
                }
            }
        }
        pushed_total
    }

    fn augment_path(&mut self, path_nodes: &[usize], path_edges: &[usize]) -> (u64, usize) {
        let mut bn = u64::MAX;
        for i in 0..path_edges.len() {
            bn = bn.min(self.adj[path_nodes[i]][path_edges[i]].cap);
        }
        let mut first_sat = path_edges.len();
        for i in 0..path_edges.len() {
            let from = path_nodes[i];
            let ei = path_edges[i];
            let to = self.adj[from][ei].to;
            let rev = self.adj[from][ei].rev;
            self.adj[from][ei].cap -= bn;
            self.adj[to][rev].cap += bn;
            if self.adj[from][ei].cap == 0 && first_sat == path_edges.len() {
                first_sat = i;
            }
        }
        (bn, first_sat)
    }

    fn max_flow(&mut self, src: usize, sink: usize) -> u64 {
        let mut total = 0u64;
        while self.bfs_levels(src, sink) {
            total = total.saturating_add(self.blocking_flow(src, sink));
        }
        total
    }

    fn reachable_from(&self, src: usize, limit: usize) -> Vec<bool> {
        let mut seen = vec![false; self.adj.len()];
        let mut queue = Vec::with_capacity(self.adj.len());
        seen[src] = true;
        queue.push(src);
        let mut head = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            for e in &self.adj[u] {
                if e.cap > 0 && !seen[e.to] {
                    seen[e.to] = true;
                    queue.push(e.to);
                }
            }
        }
        seen.truncate(limit);
        seen
    }
}

fn build_cut_plan(graph: &RpcGraph, sides: Vec<RpcSide>) -> RpcCutPlan {
    let mut client_count = 0usize;
    let mut server_count = 0usize;
    for &s in &sides {
        if s == RpcSide::Client {
            client_count += 1;
        } else {
            server_count += 1;
        }
    }
    let mut cut_edges = Vec::new();
    let mut total_wire_cost = 0u64;
    for (edge_index, e) in graph.edges.iter().enumerate() {
        let s_side = sides[e.src.0 as usize];
        let d_side = sides[e.dst.0 as usize];
        if s_side == d_side {
            continue;
        }
        let direction = if s_side == RpcSide::Client {
            CutDirection::ClientToServer
        } else {
            CutDirection::ServerToClient
        };
        total_wire_cost = total_wire_cost.saturating_add(e.wire_cost);
        cut_edges.push(CutEdge {
            edge_index,
            src: e.src,
            dst: e.dst,
            direction,
            keypath: e.keypath.clone(),
            schema_tag: e.schema_tag.clone(),
            wire_cost: e.wire_cost,
        });
    }
    cut_edges.sort_unstable_by(|a, b| {
        (a.direction, &a.keypath, a.src, a.dst, a.edge_index).cmp(&(
            b.direction,
            &b.keypath,
            b.src,
            b.dst,
            b.edge_index,
        ))
    });
    let handshake_digest = hash_handshake(&cut_edges);
    let mut plan = RpcCutPlan {
        sides,
        cut_edges,
        total_wire_cost,
        client_count,
        server_count,
        handshake_digest,
        plan_digest: [0u8; 32],
    };
    plan.plan_digest = hash_cut_plan(&plan);
    plan
}

/// Computes the exact minimum-wire-cost Client/Server RPC keypath cut over `graph`
/// honoring all authority pins, `#secret` isolation, capability-handle pinning,
/// and bijective struct-grammar serializability constraints.
pub fn solve_rpc_cut(graph: &RpcGraph) -> Result<RpcCutPlan, RpcCutError> {
    graph.validate()?;
    check_hard_constraint_feasibility(graph)?;

    let n = graph.nodes.len();
    let has_client = graph
        .nodes
        .iter()
        .any(|nd| nd.authority == AuthorityPin::ClientOnly);
    let has_server = graph
        .nodes
        .iter()
        .any(|nd| nd.authority == AuthorityPin::ServerOnly);
    if !has_server {
        return Ok(build_cut_plan(graph, vec![RpcSide::Client; n]));
    }
    if !has_client {
        return Ok(build_cut_plan(graph, vec![RpcSide::Server; n]));
    }

    let src = n;
    let sink = n + 1;
    let mut net = DinicNet::new(n + 2);
    for (idx, node) in graph.nodes.iter().enumerate() {
        match node.authority {
            AuthorityPin::ClientOnly => net.add_directed(src, idx, INF_CAP),
            AuthorityPin::ServerOnly => net.add_directed(idx, sink, INF_CAP),
            AuthorityPin::Flexible => {}
        }
    }
    for e in &graph.edges {
        let u = e.src.0 as usize;
        let v = e.dst.0 as usize;
        if u == v {
            continue;
        }
        let cap = if edge_hard_constraint(&graph.nodes, e).is_some() {
            INF_CAP
        } else {
            e.wire_cost
        };
        if cap > 0 {
            net.add_undirected(u, v, cap);
        }
    }

    let _flow = net.max_flow(src, sink);
    let on_client = net.reachable_from(src, n);
    let sides = on_client
        .into_iter()
        .map(|c| if c { RpcSide::Client } else { RpcSide::Server })
        .collect();
    Ok(build_cut_plan(graph, sides))
}

/// Validates a Client/Server boundary schema handshake digest pair (`design/05-05 §6.3`),
/// failing closed with [`RpcCutError::ContractMismatch`] (`#contractMismatch`) on divergence.
pub fn check_contract_handshake(
    client_digest: [u8; 32],
    server_digest: [u8; 32],
) -> Result<(), RpcCutError> {
    if client_digest == server_digest {
        Ok(())
    } else {
        Err(RpcCutError::ContractMismatch {
            client: client_digest,
            server: server_digest,
        })
    }
}

fn verify_cut_edges(graph: &RpcGraph, plan: &RpcCutPlan) -> Result<(), RpcCutError> {
    let mut seen_edges: FastHashSet<usize> = FastHashSet::default();
    seen_edges.reserve(plan.cut_edges.len());
    for pair in plan.cut_edges.windows(2) {
        let (a, b) = (&pair[0], &pair[1]);
        if (a.direction, &a.keypath, a.src, a.dst, a.edge_index)
            >= (b.direction, &b.keypath, b.src, b.dst, b.edge_index)
        {
            return Err(RpcCutError::PlanInvariantViolation(
                "cut_edges is not strictly sorted in canonical order",
            ));
        }
    }
    for c in &plan.cut_edges {
        if !seen_edges.insert(c.edge_index) {
            return Err(RpcCutError::PlanInvariantViolation(
                "duplicate edge_index in cut_edges",
            ));
        }
        let Some(orig) = graph.edges.get(c.edge_index) else {
            return Err(RpcCutError::PlanInvariantViolation(
                "cut edge_index out of graph edge bounds",
            ));
        };
        if plan.sides[orig.src.0 as usize] == plan.sides[orig.dst.0 as usize] {
            return Err(RpcCutError::PlanInvariantViolation(
                "cut_edges contains an edge that does not cross the partition boundary",
            ));
        }
        let expected_dir = if plan.sides[orig.src.0 as usize] == RpcSide::Client {
            CutDirection::ClientToServer
        } else {
            CutDirection::ServerToClient
        };
        if c.src != orig.src
            || c.dst != orig.dst
            || c.direction != expected_dir
            || c.wire_cost != orig.wire_cost
            || c.keypath != orig.keypath
            || c.schema_tag != orig.schema_tag
        {
            return Err(RpcCutError::PlanInvariantViolation(
                "cut edge entry diverged from graph edge metadata",
            ));
        }
    }
    Ok(())
}

/// Independently verifies every authority, security, serializability, cut-cost,
/// per-edge fidelity, and digest invariant on `plan` in strictly iterative `O(V + E)` time.
pub fn verify_rpc_cut(graph: &RpcGraph, plan: &RpcCutPlan) -> Result<(), RpcCutError> {
    graph.validate()?;
    if plan.sides.len() != graph.nodes.len() {
        return Err(RpcCutError::PlanInvariantViolation(
            "partition side vector length does not match graph node count",
        ));
    }
    if hash_handshake(&plan.cut_edges) != plan.handshake_digest {
        return Err(RpcCutError::PlanInvariantViolation(
            "RPC boundary handshake digest mismatch",
        ));
    }
    if hash_cut_plan(plan) != plan.plan_digest {
        return Err(RpcCutError::PlanInvariantViolation(
            "RPC cut plan digest mismatch",
        ));
    }
    let mut client_cnt = 0usize;
    let mut server_cnt = 0usize;
    for (idx, node) in graph.nodes.iter().enumerate() {
        match (node.authority, plan.sides[idx]) {
            (AuthorityPin::ClientOnly, RpcSide::Server)
            | (AuthorityPin::ServerOnly, RpcSide::Client) => {
                return Err(RpcCutError::PlanInvariantViolation(
                    "authority-pinned node placed on forbidden side",
                ));
            }
            (_, RpcSide::Client) => client_cnt += 1,
            (_, RpcSide::Server) => server_cnt += 1,
        }
    }
    if plan.client_count != client_cnt || plan.server_count != server_cnt {
        return Err(RpcCutError::PlanInvariantViolation(
            "client_count or server_count does not match partition sides",
        ));
    }
    let mut expected_cross = 0usize;
    let mut expected_cost = 0u64;
    for (edge_index, e) in graph.edges.iter().enumerate() {
        if plan.sides[e.src.0 as usize] != plan.sides[e.dst.0 as usize] {
            if let Some(kind) = edge_hard_constraint(&graph.nodes, e) {
                return Err(hard_constraint_error(kind, edge_index));
            }
            expected_cross += 1;
            expected_cost = expected_cost.saturating_add(e.wire_cost);
        }
    }
    if plan.cut_edges.len() != expected_cross || plan.total_wire_cost != expected_cost {
        return Err(RpcCutError::PlanInvariantViolation(
            "cut_edges or total_wire_cost does not match partition boundary",
        ));
    }
    verify_cut_edges(graph, plan)
}
