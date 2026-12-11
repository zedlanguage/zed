//! Single-wave `CompileDag` + `PeBarrierScheduler` execution, `O(V + E)`
//! Tarjan/WTO SCC fact fixpoints, guard evaluation, and Wait-SCC cycle
//! witness construction (`design/05-02 §2.10(5)`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_check::effects::FactSummary;
use zed_ds::{
    DiGraph, DiGraphBuilder, Id, NodeId, WtoElem, bourdoncle_wto_all, tarjan_scc, topo_sort,
};
use zed_hash::{FastHashMap, FastHashSet};
use zed_syntax::ast::{DeclId, ExprId};

use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, CycleWitness, EdgeKind};
use crate::fact_wave::scc_linear::{analyze_pending_guards, solve_scc_facts_linear};
use crate::fact_wave::solve::{NormalizedWave, WaveBudget};
use crate::fact_wave::{FactWaveError, FactWaveGuard, SpecFactSeed};
use crate::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};

pub(crate) struct SingleWaveStats {
    pub(crate) barriers_drained: usize,
    pub(crate) sccs_solved: usize,
    pub(crate) nodes_propagated: usize,
    pub(crate) quiescence_ok: bool,
}

struct WaveDagExecutor<'a> {
    fact_node_to_spec: &'a [Option<usize>],
    pe_nodes: &'a FastHashSet<CompileNodeId>,
    pe_done: FastHashSet<CompileNodeId>,
    barriers_drained: usize,
    sccs_solved: usize,
    nodes_propagated: usize,
    quiescence_ok: bool,
    local_facts: &'a [FactSummary],
    callees: &'a [Vec<usize>],
    seeds: &'a [&'a SpecFactSeed],
    settled: Vec<FactSummary>,
    scc_ranks: Vec<u32>,
    next_rank: u32,
}

impl DagExecutor for WaveDagExecutor<'_> {
    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        self.pe_done.insert(node);
        self.barriers_drained = self.barriers_drained.saturating_add(1);
        PeOutcome::Residualized
    }

    fn execute_check(&mut self, dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        if !all_upstream_pe_settled(dag, node, self.pe_nodes, &self.pe_done) {
            self.quiescence_ok = false;
        }
        if let Some(si) = self.fact_node_to_spec[node.index()] {
            self.solve_single_spec(si);
            self.sccs_solved = self.sccs_solved.saturating_add(1);
            self.nodes_propagated = self.nodes_propagated.saturating_add(1);
        }
        CheckOutcome::SettledDynamic
    }

    fn solve_iterable_scc(
        &mut self,
        dag: &CompileDag,
        members: &[CompileNodeId],
        wto: &[WtoElem],
    ) -> bool {
        let Some(ordered) = crate::pe_barrier::walk_wto_scc_members(members, wto) else {
            return false;
        };
        for &(m, _) in &ordered {
            if !all_upstream_pe_settled(dag, m, self.pe_nodes, &self.pe_done) {
                self.quiescence_ok = false;
            }
        }
        let spec_members: Vec<usize> = ordered
            .iter()
            .filter_map(|&(m, _)| self.fact_node_to_spec[m.index()])
            .collect();
        if !spec_members.is_empty() {
            self.solve_scc_wto(&spec_members);
            self.sccs_solved = self.sccs_solved.saturating_add(1);
            self.nodes_propagated = self.nodes_propagated.saturating_add(spec_members.len());
        }
        true
    }
}

impl WaveDagExecutor<'_> {
    fn solve_single_spec(&mut self, si: usize) {
        let mut acc = self.local_facts[si].clone();
        for &callee in &self.callees[si] {
            if callee != si {
                acc.join_in_place(&self.settled[callee]);
            }
        }
        if self.seeds[si].clears_taints {
            acc.taints.clear();
        }
        self.settled[si] = acc;
        self.scc_ranks[si] = self.next_rank;
        self.next_rank = self.next_rank.saturating_add(1);
    }

    fn solve_scc_wto(&mut self, members: &[usize]) {
        let rank = self.next_rank;
        self.next_rank = self.next_rank.saturating_add(1);
        let idx_local: FastHashMap<usize, usize> =
            members.iter().enumerate().map(|(li, &m)| (m, li)).collect();
        let mut locals = Vec::with_capacity(members.len());
        let mut clears = Vec::with_capacity(members.len());
        let mut intra = vec![Vec::new(); members.len()];
        let mut ext_joined = vec![FactSummary::empty(); members.len()];
        for (li, &m) in members.iter().enumerate() {
            locals.push(self.local_facts[m].clone());
            clears.push(self.seeds[m].clears_taints);
            for &callee in &self.callees[m] {
                if let Some(&cl) = idx_local.get(&callee) {
                    intra[li].push(cl);
                } else {
                    ext_joined[li].join_in_place(&self.settled[callee]);
                }
            }
        }
        let solved = solve_scc_facts_linear(&locals, &clears, &intra, &ext_joined);
        for (&m, facts) in members.iter().zip(solved) {
            self.settled[m] = facts;
            self.scc_ranks[m] = rank;
        }
    }
}

fn all_upstream_pe_settled(
    dag: &CompileDag,
    node: CompileNodeId,
    pe_nodes: &FastHashSet<CompileNodeId>,
    pe_done: &FastHashSet<CompileNodeId>,
) -> bool {
    dag.incoming(node).iter().all(|&(src, kind)| {
        kind != EdgeKind::PeOutcome || !pe_nodes.contains(&src) || pe_done.contains(&src)
    })
}

pub(crate) fn run_single_quiescent_wave(
    norm: &NormalizedWave<'_>,
    local_facts: &[FactSummary],
    callees: &[Vec<usize>],
    budget: &mut WaveBudget,
) -> Result<(Vec<FactSummary>, Vec<u32>, SingleWaveStats), FactWaveError> {
    let n = norm.seeds.len();
    let mut dag = CompileDag::new();
    let mut fact_nodes = Vec::with_capacity(n);
    let mut pe_nodes = FastHashSet::default();

    for (i, seed) in norm.seeds.iter().enumerate() {
        budget.tick(1)?;
        let f_node = dag.add_node(
            CompileNodeKind::Effects(u32::try_from(i).unwrap_or(u32::MAX)),
            format!("facts::{:?}", seed.id),
            seed.span,
        );
        fact_nodes.push(f_node);
        if seed.has_pe_barrier {
            let pe_node = dag.add_node(
                CompileNodeKind::PeSpecialize {
                    def: seed.source_def,
                    spec_key: seed.canonical_hash.as_digest(),
                },
                format!("pe::{:?}", seed.id),
                seed.span,
            );
            pe_nodes.insert(pe_node);
            dag.add_edge(pe_node, f_node, EdgeKind::PeOutcome);
        }
    }
    for (caller, adj) in callees.iter().enumerate() {
        for &callee in adj {
            budget.tick(1)?;
            dag.add_edge(fact_nodes[callee], fact_nodes[caller], EdgeKind::HardDep);
        }
    }

    let mut fact_node_to_spec = vec![None; dag.len()];
    for (i, &fnid) in fact_nodes.iter().enumerate() {
        fact_node_to_spec[fnid.index()] = Some(i);
    }
    let mut exec = WaveDagExecutor {
        fact_node_to_spec: &fact_node_to_spec,
        pe_nodes: &pe_nodes,
        pe_done: FastHashSet::default(),
        barriers_drained: 0,
        sccs_solved: 0,
        nodes_propagated: 0,
        quiescence_ok: true,
        local_facts,
        callees,
        seeds: &norm.seeds,
        settled: vec![FactSummary::empty(); n],
        scc_ranks: vec![0; n],
        next_rank: 0,
    };
    let mut sched = PeBarrierScheduler::new(&dag);
    let _metrics = sched.run(&dag, &mut exec);
    let stats = SingleWaveStats {
        barriers_drained: exec.barriers_drained,
        sccs_solved: exec.sccs_solved,
        nodes_propagated: exec.nodes_propagated,
        quiescence_ok: exec.quiescence_ok,
    };
    Ok((exec.settled, exec.scc_ranks, stats))
}

pub(crate) fn evaluate_pending_guards(
    norm: &NormalizedWave<'_>,
    callees: &[Vec<usize>],
    facts: &[FactSummary],
    guard_state: &mut [Option<bool>],
    guard_decisions: &mut Vec<(u32, bool)>,
    pruned_edges_severed: &mut usize,
    budget: &mut WaveBudget,
) -> Result<bool, FactWaveError> {
    let pending_edges: Vec<(usize, usize)> = norm
        .guards
        .iter()
        .enumerate()
        .filter(|&(gi, _)| guard_state[gi].is_none())
        .map(|(_, g)| (g.owner, g.subject))
        .collect();
    if pending_edges.is_empty() {
        return Ok(false);
    }
    budget.tick(u64::try_from(norm.seeds.len() + pending_edges.len()).unwrap_or(u64::MAX))?;
    let analysis = analyze_pending_guards(norm.seeds.len(), callees, &pending_edges);
    for (gi, g) in norm.guards.iter().enumerate() {
        if guard_state[gi].is_some() {
            continue;
        }
        if analysis.scc_of[g.owner] == analysis.scc_of[g.subject] {
            let path = match find_paradox_path(&analysis.dep_adj, g.subject, g.owner) {
                Some(p) => p,
                None => vec![g.subject, g.owner],
            };
            let witness = build_once_cycle_witness(norm, g.spec, &path);
            return Err(FactWaveError::SelfReferentialFactGuard {
                guard_id: g.spec.id,
                witness,
            });
        }
    }
    let mut any_changed = false;
    for (gi, g) in norm.guards.iter().enumerate() {
        if guard_state[gi].is_some() || analysis.has_pending_in_cone[g.subject] {
            continue;
        }
        budget.tick(1)?;
        let decision = g.spec.predicate.matches(&facts[g.subject]);
        guard_state[gi] = Some(decision);
        guard_decisions.push((g.spec.id, decision));
        if !norm.seeds[g.owner].is_cryptosafe {
            let dead_len = if decision {
                g.else_callees.len()
            } else {
                g.then_callees.len()
            };
            *pruned_edges_severed = pruned_edges_severed.saturating_add(dead_len);
        }
        any_changed = true;
    }
    Ok(any_changed)
}

fn find_paradox_path(callees: &[Vec<usize>], subject: usize, owner: usize) -> Option<Vec<usize>> {
    if subject == owner {
        return Some(vec![owner]);
    }
    let n = callees.len();
    let mut parent = vec![usize::MAX; n];
    let mut visited = vec![false; n];
    let mut q = VecDeque::new();
    visited[subject] = true;
    q.push_back(subject);
    while let Some(u) = q.pop_front() {
        for &v in &callees[u] {
            if !visited[v] {
                visited[v] = true;
                parent[v] = u;
                if v == owner {
                    let mut path = vec![owner];
                    let mut cur = u;
                    while cur != subject {
                        path.push(cur);
                        cur = parent[cur];
                    }
                    path.push(subject);
                    path.reverse();
                    return Some(path);
                }
                q.push_back(v);
            }
        }
    }
    None
}

fn build_once_cycle_witness(
    norm: &NormalizedWave<'_>,
    guard: &FactWaveGuard,
    call_path: &[usize],
) -> CycleWitness {
    let mut dag = CompileDag::new();
    let guard_node = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(guard.id),
            if_expr: ExprId(guard.id),
            then_node: None,
            else_node: None,
        },
        format!("fact_guard#{}", guard.id),
        guard.span,
    );
    let mut spec_nodes = Vec::with_capacity(call_path.len());
    for &si in call_path {
        let s = norm.seeds[si];
        spec_nodes.push(dag.add_node(
            CompileNodeKind::Effects(u32::try_from(si).unwrap_or(u32::MAX)),
            format!("facts::{:?}", s.id),
            s.span,
        ));
    }
    if let (Some(&subj_node), Some(&owner_node)) = (spec_nodes.first(), spec_nodes.last()) {
        dag.add_edge(subj_node, guard_node, EdgeKind::PePrecondition);
        dag.add_edge(guard_node, owner_node, EdgeKind::PeOutcome);
        for pair in spec_nodes.windows(2) {
            dag.add_edge(pair[1], pair[0], EdgeKind::HardDep);
        }
    }
    let waiting = vec![true; dag.len()];
    if let Some(w) = dag
        .extract_once_cycle_witnesses(&waiting)
        .into_iter()
        .next()
    {
        w
    } else {
        CycleWitness {
            once_node: guard_node,
            cycle_nodes: vec![guard_node, guard_node],
        }
    }
}

pub(crate) fn solve_dirty_subgraph_sccs(
    g: &DiGraph,
) -> (Vec<Vec<usize>>, Vec<u32>, Vec<Vec<WtoElem>>) {
    let scc = tarjan_scc(g);
    let num_c = scc.components.len();
    let mut cond_b = DiGraphBuilder::with_nodes(num_c);
    for u in 0..g.node_count() {
        let cu = scc.component_of[u];
        for &v in g.successors(NodeId(u as u32)) {
            let cv = scc.component_of[v.index()];
            if cu != cv {
                cond_b.add_edge(NodeId(cu), NodeId(cv));
            }
        }
    }
    let order = topo_sort(&cond_b.build()).unwrap_or_default();
    let mut ordered_comps = Vec::with_capacity(num_c);
    let mut comp_rank = vec![0u32; num_c];
    for (rank, cid) in order.into_iter().enumerate() {
        let ci = cid.index();
        comp_rank[ci] = u32::try_from(rank).unwrap_or(u32::MAX);
        let mut members: Vec<usize> = scc.components[ci].iter().map(|n| n.index()).collect();
        members.sort_unstable();
        ordered_comps.push(members);
    }
    let wtos = ordered_comps
        .iter()
        .map(|comp| {
            let mut sb = DiGraphBuilder::with_nodes(comp.len());
            let mut loc = FastHashMap::default();
            for (li, &g_idx) in comp.iter().enumerate() {
                loc.insert(g_idx, li as u32);
            }
            for (li, &g_idx) in comp.iter().enumerate() {
                for &v in g.successors(NodeId(g_idx as u32)) {
                    if let Some(&vl) = loc.get(&v.index()) {
                        sb.add_edge(NodeId(li as u32), NodeId(vl));
                    }
                }
            }
            bourdoncle_wto_all(&sb.build())
        })
        .collect();
    let node_rank = scc
        .component_of
        .iter()
        .map(|&c| comp_rank[c as usize])
        .collect();
    (ordered_comps, node_rank, wtos)
}
