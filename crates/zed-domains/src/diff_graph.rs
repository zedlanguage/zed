//! Tractable `O((V + E) log V)` sparse difference-constraint solver.
//!
//! Solves systems of difference constraints (`x_j - x_i <= c`) and unary bounds
//! (`lo <= x_i <= hi`) using `zed_ds::{DiGraph, tarjan_scc}`:
//! - Unary bounds are decoupled from binary variable SCCs so per-variable
//!   `[lo, hi]` ranges never merge independent variables into a coupled cycle.
//! - Acyclic (DAG) SCCs: exact `O(V + E)` topological shortest paths.
//! - Simple single-cycle SCCs (`|E_C| == |C|`, including equality chains `x == y`):
//!   exact `O(|C|)` cycle-sum check + 2-pass exact potential propagation.
//! - Non-negative-weight SCCs: exact `O((|C| + |E_C|) log |C|)` Dijkstra.
//! - Multi-cycle negative-weight SCCs: deterministically refused via
//!   [`DomainRefusal`] (`CoupledDenseSystem`) — never `O(V^3)` or heuristic caps.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::{DiGraph, NodeId, SccResult, tarjan_scc};
use zed_num::Int;

use crate::bound::Bound;
use crate::constraint::DiffConstraint;
use crate::interval::Interval;
use crate::refusal::DomainRefusal;

/// Outcome of solving a [`DiffGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiffSolution {
    /// Constraints are mathematically unsatisfiable (witnessed by a negative cycle
    /// or contradictory bounds `lo > hi`).
    Unsat,
    /// Constraints are satisfiable with canonical integer `model` and tightened
    /// unary [`Interval`] `bounds` for every variable `0..var_count`.
    Sat {
        /// Tightened per-variable integer intervals inferred from the system.
        bounds: Vec<Interval>,
        /// Deterministic canonical satisfying integer assignment (verified).
        model: Vec<Int>,
    },
}

/// Sparse difference-constraint system over `0..var_count`.
#[derive(Clone, Debug, Default)]
pub struct DiffGraph {
    var_count: usize,
    constraints: Vec<DiffConstraint>,
}

/// Decoupled unary bounds and deduplicated binary edges over `0..var_count`.
struct DiffSystem {
    unary_hi: Vec<Option<Int>>,
    unary_neg_lo: Vec<Option<Int>>,
    edges: Vec<(u32, u32, Int)>,
}

/// Flat CSR weighted graph built deterministically from deduplicated edges.
struct WeightedCsr {
    graph: DiGraph,
    offsets: Vec<usize>,
    weights: Vec<Int>,
}

impl WeightedCsr {
    fn outgoing(&self, u: NodeId) -> impl Iterator<Item = (NodeId, &Int)> {
        let idx = u.index();
        let succs = self.graph.successors(u);
        let start = self.offsets[idx];
        let end = self.offsets[idx + 1];
        succs.iter().copied().zip(self.weights[start..end].iter())
    }
}

impl DiffGraph {
    /// Creates an empty difference-constraint system for `var_count` variables.
    #[must_use]
    pub const fn new(var_count: usize) -> Self {
        Self {
            var_count,
            constraints: Vec::new(),
        }
    }

    /// Returns the number of declared variables.
    #[must_use]
    pub const fn var_count(&self) -> usize {
        self.var_count
    }

    /// Appends a constraint, checking that all referenced variables are in bounds.
    pub fn add(&mut self, constraint: DiffConstraint) -> Result<(), DomainRefusal> {
        match &constraint {
            DiffConstraint::Diff { to, from, .. } => {
                self.check_var(to.0)?;
                self.check_var(from.0)?;
            }
            DiffConstraint::Upper { var, .. } | DiffConstraint::Lower { var, .. } => {
                self.check_var(var.0)?;
            }
        }
        self.constraints.push(constraint);
        Ok(())
    }

    /// Appends a constraint whose variable indices have already been validated
    /// to lie within `0..self.var_count`.
    pub(crate) fn push_checked(&mut self, constraint: DiffConstraint) {
        self.constraints.push(constraint);
    }

    fn check_var(&self, raw: u32) -> Result<(), DomainRefusal> {
        if (raw as usize) >= self.var_count {
            Err(DomainRefusal::var_out_of_bounds(raw, self.var_count))
        } else {
            Ok(())
        }
    }

    /// Solves the system in guaranteed `O((V + E) log V)` time, refusing
    /// multi-cycle negative-weight SCCs deterministically.
    pub fn solve(&self) -> Result<DiffSolution, DomainRefusal> {
        let Some(sys) = extract_system(self.var_count, &self.constraints) else {
            return Ok(DiffSolution::Unsat);
        };
        let fwd = build_weighted_csr(self.var_count, &sys.edges);
        let scc = tarjan_scc(&fwd.graph);
        let Some(kinds) = classify_sccs(&fwd, &scc)? else {
            return Ok(DiffSolution::Unsat);
        };
        let rev_edges: Vec<(u32, u32, Int)> = sys
            .edges
            .iter()
            .map(|(u, v, w)| (*v, *u, w.clone()))
            .collect();
        let rev = build_weighted_csr(self.var_count, &rev_edges);

        // Pass 1 & 2: exact tight upper (`hi*`) and lower (`lo*`) bounds.
        let mut dist_hi = sys.unary_hi;
        propagate_scc_potentials(&fwd, &scc, &kinds, true, &mut dist_hi);
        let mut dist_neg_lo = sys.unary_neg_lo;
        propagate_scc_potentials(&rev, &scc, &kinds, false, &mut dist_neg_lo);

        let mut bounds = Vec::with_capacity(self.var_count);
        for v in 0..self.var_count {
            let lo = dist_neg_lo[v]
                .as_ref()
                .map_or(Bound::NegInf, |d| Bound::Finite(d.neg()));
            let hi = dist_hi[v]
                .as_ref()
                .map_or(Bound::PosInf, |d| Bound::Finite(d.clone()));
            let iv = Interval::closed(lo, hi);
            if iv.is_empty() {
                return Ok(DiffSolution::Unsat);
            }
            bounds.push(iv);
        }

        // Pass 3 & 4: exact integer model satisfying all unary + binary constraints.
        let model = extract_model(&fwd, &rev, &scc, &kinds, &dist_hi, &dist_neg_lo);
        Ok(DiffSolution::Sat { bounds, model })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SccKind {
    Singleton,
    SimpleCycle,
    NonNegative,
}

fn extract_system(var_count: usize, constraints: &[DiffConstraint]) -> Option<DiffSystem> {
    let mut unary_hi: Vec<Option<Int>> = vec![None; var_count];
    let mut unary_neg_lo: Vec<Option<Int>> = vec![None; var_count];
    let mut raw: Vec<(u32, u32, Int)> = Vec::with_capacity(constraints.len());
    for c in constraints {
        match c {
            DiffConstraint::Diff { to, from, bound } => {
                raw.push((from.0, to.0, bound.clone()));
            }
            DiffConstraint::Upper { var, bound } => {
                relax_edge(&mut unary_hi, var.0 as usize, bound.clone());
            }
            DiffConstraint::Lower { var, bound } => {
                relax_edge(&mut unary_neg_lo, var.0 as usize, bound.neg());
            }
        }
    }
    raw.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut edges: Vec<(u32, u32, Int)> = Vec::with_capacity(raw.len());
    for (u, v, w) in raw {
        if u == v {
            if w.is_negative() {
                return None;
            }
            continue;
        }
        if let Some((lu, lv, _)) = edges.last()
            && *lu == u
            && *lv == v
        {
            continue;
        }
        edges.push((u, v, w));
    }
    Some(DiffSystem {
        unary_hi,
        unary_neg_lo,
        edges,
    })
}

fn extract_model(
    fwd: &WeightedCsr,
    rev: &WeightedCsr,
    scc: &SccResult,
    kinds: &[SccKind],
    dist_hi: &[Option<Int>],
    dist_neg_lo: &[Option<Int>],
) -> Vec<Int> {
    let n = dist_hi.len();
    let mut neg_m: Vec<Option<Int>> = Vec::with_capacity(n);
    for v in 0..n {
        let seed = match &dist_hi[v] {
            Some(hi) => Some(hi.neg()),
            None => dist_neg_lo[v].clone(),
        };
        neg_m.push(seed);
    }
    propagate_scc_potentials(rev, scc, kinds, false, &mut neg_m);

    let mut m: Vec<Option<Int>> = neg_m
        .into_iter()
        .map(|entry| Some(entry.map_or_else(Int::zero, |d| d.neg())))
        .collect();
    propagate_scc_potentials(fwd, scc, kinds, true, &mut m);
    m.into_iter()
        .map(|entry| entry.unwrap_or_else(Int::zero))
        .collect()
}

fn build_weighted_csr(node_count: usize, edges: &[(u32, u32, Int)]) -> WeightedCsr {
    let pairs: Vec<(NodeId, NodeId)> = edges
        .iter()
        .map(|&(u, v, _)| (NodeId(u), NodeId(v)))
        .collect();
    let graph = DiGraph::from_edges(node_count, &pairs);
    let mut offsets = vec![0usize; node_count + 1];
    for &(u, _, _) in edges {
        offsets[u as usize + 1] += 1;
    }
    for i in 1..=node_count {
        offsets[i] += offsets[i - 1];
    }
    let mut cursor = offsets[..node_count].to_vec();
    let mut weights = vec![Int::zero(); edges.len()];
    for (u, _, w) in edges {
        let slot = cursor[*u as usize];
        cursor[*u as usize] += 1;
        weights[slot] = w.clone();
    }
    WeightedCsr {
        graph,
        offsets,
        weights,
    }
}

fn classify_sccs(
    csr: &WeightedCsr,
    scc: &SccResult,
) -> Result<Option<Vec<SccKind>>, DomainRefusal> {
    let mut kinds = Vec::with_capacity(scc.components.len());
    for (comp_id, comp) in scc.components.iter().enumerate() {
        if comp.len() <= 1 {
            kinds.push(SccKind::Singleton);
            continue;
        }
        let cid = u32::try_from(comp_id).unwrap_or(u32::MAX);
        let mut all_non_neg = true;
        let mut is_simple_cycle = true;
        let mut cycle_sum = Int::zero();
        for &u in comp {
            let mut internal_deg = 0usize;
            for (v, w) in csr.outgoing(u) {
                if scc.component_of[v.index()] == cid {
                    internal_deg += 1;
                    if w.is_negative() {
                        all_non_neg = false;
                    }
                    cycle_sum = cycle_sum.add(w);
                }
            }
            if internal_deg != 1 {
                is_simple_cycle = false;
            }
        }
        if is_simple_cycle {
            if cycle_sum.is_negative() {
                return Ok(None);
            }
            kinds.push(SccKind::SimpleCycle);
        } else if all_non_neg {
            kinds.push(SccKind::NonNegative);
        } else {
            return Err(DomainRefusal::coupled_dense_system(format!(
                "difference-constraint SCC of {} vertices has multiple negative-weight cycles",
                comp.len()
            )));
        }
    }
    Ok(Some(kinds))
}

fn propagate_scc_potentials(
    csr: &WeightedCsr,
    scc: &SccResult,
    kinds: &[SccKind],
    reverse_scc_order: bool,
    dist: &mut [Option<Int>],
) {
    let total = scc.components.len();
    for step in 0..total {
        let comp_id = if reverse_scc_order {
            total - 1 - step
        } else {
            step
        };
        let cid = u32::try_from(comp_id).unwrap_or(u32::MAX);
        let comp = &scc.components[comp_id];
        match kinds[comp_id] {
            SccKind::Singleton => {}
            SccKind::SimpleCycle => relax_simple_cycle(csr, scc, cid, comp, dist),
            SccKind::NonNegative => relax_non_negative_dijkstra(csr, scc, cid, comp, dist),
        }
        for &u in comp {
            let Some(du) = dist[u.index()].clone() else {
                continue;
            };
            for (v, w) in csr.outgoing(u) {
                if scc.component_of[v.index()] != cid {
                    relax_edge(dist, v.index(), du.add(w));
                }
            }
        }
    }
}

fn relax_simple_cycle(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    dist: &mut [Option<Int>],
) {
    let mut cycle = Vec::with_capacity(comp.len());
    let mut cur = comp[0];
    for _ in 0..comp.len() {
        let mut next_edge = None;
        for (v, w) in csr.outgoing(cur) {
            if scc.component_of[v.index()] == cid {
                next_edge = Some((v, w));
                break;
            }
        }
        let Some((next_v, w)) = next_edge else {
            break;
        };
        cycle.push((cur, next_v, w));
        cur = next_v;
    }
    // Two linear passes around a non-negative simple cycle yield exact shortest paths.
    for _ in 0..2 {
        for &(u, v, w) in &cycle {
            if let Some(du) = &dist[u.index()] {
                let cand = du.add(w);
                relax_edge(dist, v.index(), cand);
            }
        }
    }
}

fn relax_non_negative_dijkstra(
    csr: &WeightedCsr,
    scc: &SccResult,
    cid: u32,
    comp: &[NodeId],
    dist: &mut [Option<Int>],
) {
    let mut heap: BinaryHeap<Reverse<(Int, NodeId)>> = BinaryHeap::new();
    for &u in comp {
        if let Some(du) = &dist[u.index()] {
            heap.push(Reverse((du.clone(), u)));
        }
    }
    while let Some(Reverse((d, u))) = heap.pop() {
        if dist[u.index()].as_ref().is_some_and(|cur| *cur < d) {
            continue;
        }
        for (v, w) in csr.outgoing(u) {
            if scc.component_of[v.index()] == cid {
                let cand = d.add(w);
                if relax_edge(dist, v.index(), cand.clone()) {
                    heap.push(Reverse((cand, v)));
                }
            }
        }
    }
}

fn relax_edge(dist: &mut [Option<Int>], target: usize, cand: Int) -> bool {
    match &dist[target] {
        Some(cur) if *cur <= cand => false,
        _ => {
            dist[target] = Some(cand);
            true
        }
    }
}
