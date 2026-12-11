//! Linear-time shortest-cycle witness extraction for waiting `Once` SCCs.

use std::collections::VecDeque;

use zed_ds::{DiGraph, DiGraphBuilder, Id, NodeId, WtoElem, tarjan_scc};

use crate::dag::{CompileDag, CompileNodeId, CycleWitness, DagAnalysis, EdgeKind, NodeClass};

/// Iteratively flattens a Bourdoncle Weak Topological Ordering `wto` over
/// `members` into exact `(node_id, is_wto_head)` visitation order (`O(|members|)`),
/// returning `None` if `wto` contains out-of-bounds indices, duplicates, or omits
/// any member of `members`.
#[must_use]
pub fn walk_wto_scc_members(
    members: &[CompileNodeId],
    wto: &[WtoElem],
) -> Option<Vec<(CompileNodeId, bool)>> {
    if members.is_empty() {
        return wto.is_empty().then(Vec::new);
    }
    let mut seen = vec![false; members.len()];
    let mut ordered = Vec::with_capacity(members.len());
    let mut work: Vec<(&[WtoElem], usize)> = vec![(wto, 0)];
    while let Some((slice, idx)) = work.pop() {
        if idx >= slice.len() {
            continue;
        }
        work.push((slice, idx + 1));
        match &slice[idx] {
            WtoElem::Vertex(v) => {
                let loc = v.index();
                if loc >= members.len() || seen[loc] {
                    return None;
                }
                seen[loc] = true;
                ordered.push((members[loc], false));
            }
            WtoElem::Component { head, body } => {
                let loc = head.index();
                if loc >= members.len() || seen[loc] {
                    return None;
                }
                seen[loc] = true;
                ordered.push((members[loc], true));
                work.push((body, 0));
            }
        }
    }
    (ordered.len() == members.len()).then_some(ordered)
}

struct BfsScratch {
    parent: Vec<usize>,
    visit_gen: Vec<u32>,
    cur_gen: u32,
    queue: VecDeque<usize>,
}

impl BfsScratch {
    fn new(node_count: usize) -> Self {
        Self {
            parent: vec![usize::MAX; node_count],
            visit_gen: vec![0; node_count],
            cur_gen: 0,
            queue: VecDeque::new(),
        }
    }

    fn next_generation(&mut self) -> u32 {
        self.cur_gen = self.cur_gen.wrapping_add(1);
        if self.cur_gen == 0 {
            self.visit_gen.fill(0);
            self.cur_gen = 1;
        }
        self.queue.clear();
        self.cur_gen
    }
}

/// Isolates every bottom waiting SCC containing at least one [`NodeClass::Once`]
/// node via `zed_ds::tarjan_scc` and extracts a deterministic shortest-cycle
/// BFS witness anchored at the canonically smallest `Once` vertex in `O(V + E)`
/// total time and scratch space.
pub(crate) fn extract_once_cycle_witnesses(
    dag: &CompileDag,
    waiting: &[bool],
) -> Vec<CycleWitness> {
    let (wait_nodes, to_local, g) = build_waiting_subgraph(dag, waiting);
    if wait_nodes.is_empty() {
        return Vec::new();
    }
    let scc = tarjan_scc(&g);
    let mut scratch = BfsScratch::new(g.node_count());
    let mut witnesses = Vec::new();

    for comp in &scc.components {
        let Some(&first_node) = comp.first() else {
            continue;
        };
        let comp_id = scc.component_of[first_node.index()];
        let has_external_pred = comp.iter().any(|&u_node| {
            dag.incoming(wait_nodes[u_node.index()])
                .iter()
                .any(|&(p_glob, _)| {
                    to_local[p_glob.index()]
                        .is_some_and(|p_loc| scc.component_of[p_loc as usize] != comp_id)
                })
        });
        if has_external_pred {
            continue;
        }
        let anchor_loc = comp
            .iter()
            .map(|n| n.index())
            .filter(|&loc| {
                dag.node(wait_nodes[loc])
                    .is_some_and(|nd| nd.kind.class() == NodeClass::Once)
            })
            .min()
            .or_else(|| {
                comp.iter()
                    .map(|n| n.index())
                    .filter(|&loc| {
                        dag.outgoing(wait_nodes[loc]).iter().any(|&(v_glob, kind)| {
                            matches!(kind, EdgeKind::PePrecondition | EdgeKind::PeOutcome)
                                && to_local[v_glob.index()].is_some_and(|v_loc| {
                                    scc.component_of[v_loc as usize] == comp_id
                                })
                        })
                    })
                    .min()
            });
        let Some(anchor_loc) = anchor_loc else {
            continue;
        };
        if let Some(path) = shortest_cycle_bfs(
            &g,
            anchor_loc,
            comp_id,
            &scc.component_of,
            &wait_nodes,
            &mut scratch,
        ) {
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
    dag: &CompileDag,
    waiting: &[bool],
) -> (Vec<CompileNodeId>, Vec<Option<u32>>, DiGraph) {
    let mut wait_nodes = Vec::new();
    let mut to_local = vec![None; dag.len()];
    for (i, &is_w) in waiting.iter().enumerate() {
        if is_w {
            to_local[i] = Some(wait_nodes.len() as u32);
            wait_nodes.push(CompileNodeId(i as u32));
        }
    }
    let mut b = DiGraphBuilder::with_nodes(wait_nodes.len());
    for (u_loc, &u_glob) in wait_nodes.iter().enumerate() {
        for &(v_glob, _) in dag.outgoing(u_glob) {
            if let Some(v_loc) = to_local[v_glob.index()] {
                b.add_edge(NodeId(u_loc as u32), NodeId(v_loc));
            }
        }
    }
    (wait_nodes, to_local, b.build())
}

fn shortest_cycle_bfs(
    g: &DiGraph,
    start: usize,
    comp_id: u32,
    component_of: &[u32],
    wait_nodes: &[CompileNodeId],
    scratch: &mut BfsScratch,
) -> Option<Vec<CompileNodeId>> {
    let epoch = scratch.next_generation();
    for &succ in g.successors(NodeId(start as u32)) {
        let s = succ.index();
        if component_of[s] != comp_id {
            continue;
        }
        if s == start {
            return Some(vec![wait_nodes[start], wait_nodes[start]]);
        }
        if scratch.visit_gen[s] != epoch {
            scratch.visit_gen[s] = epoch;
            scratch.parent[s] = start;
            scratch.queue.push_back(s);
        }
    }

    while let Some(u) = scratch.queue.pop_front() {
        for &succ in g.successors(NodeId(u as u32)) {
            let v = succ.index();
            if component_of[v] != comp_id {
                continue;
            }
            if v == start {
                return Some(reconstruct_cycle(start, u, &scratch.parent, wait_nodes));
            }
            if scratch.visit_gen[v] != epoch {
                scratch.visit_gen[v] = epoch;
                scratch.parent[v] = u;
                scratch.queue.push_back(v);
            }
        }
    }
    None
}

fn reconstruct_cycle(
    start: usize,
    end: usize,
    parent: &[usize],
    wait_nodes: &[CompileNodeId],
) -> Vec<CompileNodeId> {
    let mut rev = vec![wait_nodes[start], wait_nodes[end]];
    let mut cur = end;
    while parent[cur] != usize::MAX {
        let p = parent[cur];
        rev.push(wait_nodes[p]);
        if p == start {
            break;
        }
        cur = p;
    }
    rev.reverse();
    rev
}

pub(crate) fn compute_initial_degrees(
    dag: &CompileDag,
    analysis: &DagAnalysis,
) -> (Vec<u32>, Vec<bool>) {
    let n = dag.len();
    let (mut unresolved, mut is_pe) = (vec![0u32; n], vec![false; n]);
    for i in 0..n {
        let id = CompileNodeId(i as u32);
        is_pe[i] = dag.node(id).is_some_and(|nd| nd.kind.is_initial_pe());
        let my_scc = analysis.node_iterable_scc[i];
        for &(pred, _) in dag.incoming(id) {
            if !(my_scc.is_some() && my_scc == analysis.node_iterable_scc[pred.index()]) {
                unresolved[i] = unresolved[i].saturating_add(1);
            }
        }
    }
    (unresolved, is_pe)
}

pub(crate) fn propagate_initial_pe_dirty(
    dag: &CompileDag,
    analysis: &DagAnalysis,
    is_pe: &[bool],
) -> (Vec<u32>, Vec<bool>) {
    let n = dag.len();
    let (mut dirty, mut contam) = (vec![0u32; n], vec![false; n]);
    let mut scc_done = vec![false; analysis.iterable_sccs.len()];
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (analysis.topo_rank[i], i));
    for u in order {
        if let Some(si) = analysis.node_iterable_scc[u] {
            if !scc_done[si] {
                scc_done[si] = true;
                let ms = &analysis.iterable_sccs[si];
                if ms.iter().any(|&m| is_pe[m.index()] || dirty[m.index()] > 0) {
                    for &m in ms {
                        contam[m.index()] = true;
                        for &(v, _) in dag.outgoing(m) {
                            if analysis.node_iterable_scc[v.index()] != Some(si) {
                                dirty[v.index()] = dirty[v.index()].saturating_add(1);
                            }
                        }
                    }
                }
            }
        } else if is_pe[u] || dirty[u] > 0 {
            contam[u] = true;
            for &(v, _) in dag.outgoing(CompileNodeId(u as u32)) {
                dirty[v.index()] = dirty[v.index()].saturating_add(1);
            }
        }
    }
    (dirty, contam)
}
